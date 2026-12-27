import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 91266713354278) (lf 57349)) (node (lf 127005875298439) (lf 1135026963804553306) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 9298077849736501100602) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 134154378182751) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033385995) (lf 107212047908880) (lf 936857586492817464) (lf 5033385995)) (node (lf 8929043885775664726162) (lf 7896134284241535614992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950551) (lf 9298140911126400680014) (lf 16711950551) (lf 16711950551)) (node (lf 8255266907) (lf 936857583540027404) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570453523) (lf 1008913529384468508) (lf 8560235113882099269700) (lf 5570453523)) (node (lf 66524279119897) (lf 1135024762163740696) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 105015306240036) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 882786898073387028) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 102265520717882) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512599404548) (lf 1135002771931004974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960523) (lf 1004411580903374904) (lf 7449960523) (lf 7449960523)) (node (lf 3522871) (lf 134148203708452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3441009) (lf 9003056034351061729318) (lf 1597575)) (node (lf 1333122668064718884) (lf 837748699420622864) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 114912858316945) (lf 1117004865827602496) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641205941) (lf 127550597431391) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9887797112474236461066) (lf 89620666875928) (lf 1044936275599786040) (lf 9887797112474236461066)) (node (lf 64325524332597) (lf 1116978477548142616) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331803290) (lf 666609717040283660) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366077) (lf 9003056020057410568204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836931263069331474) (lf 927837191689322542) (lf 1044943972181180486) (lf 10182836931263069331474)) (node (lf 102816351084699) (lf 9150395794262824747036) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 14966980644) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1044916484390486036) (lf 3178765) (lf 3178765))) (node (node (lf 87971467526284) (lf 112163272884288) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007486173319) (lf 9150422829054728552500) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788191944845590604) (lf 127550328660028) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 945866977925742628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 936849889508655154) (lf 4630814725)) (node (lf 61026049810471) (lf 8264843985735028801552) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 1117004865827602504) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 114358604824588) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 113262784528408) (lf 111056849027132) (lf 1140973575)) (node (lf 134152768102548) (lf 100060390408216) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492372788972978204) (lf 81370236092436) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 6789149498030877360148) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 918841538447507508) (lf 9003056054142271029322) (lf 5838921751)) (node (lf 68723839311925) (lf 1134992876326354972) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214782563847118569510) (lf 860285396503117862) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424537) (lf 828755793682972708) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 117660831105096) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 9150503893848021368884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 1044957722250641476) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 134148203970596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13356032135) (lf 13086752803) (lf 9003056040948131495986) (lf 13356032135)) (node (lf 63225610018867) (lf 1008885487811166224) (lf 63225610018867) (lf 63225610018867)) (node (lf 1613973) (lf 7896134317226884448332) (lf 1613973) (lf 1613973)) (node (lf 136905775456441) (lf 8560117989505461846028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 7453376426261984362564) (lf 13892968591)) (node (lf 1515577) (lf 113254932742168) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 114359142178836) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 828743701471100948) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 100066497462326) (lf 127550597431388) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 8265123215508996046876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 91266713640998) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 101159096746020) (lf 3457321) (lf 3457321))) (node (node (lf 15100813457) (lf 963883583041880142) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 1116992771199598646) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 1004418179181199434) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 801732000385220646) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 882796793678037030) (lf 155655)) (node (lf 1035927981061849222) (lf 1117015865977405536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339913230) (lf 9298276008120105762874) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681396) (lf 1044950569250971730) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 9002902921859335503928) (lf 11476770955)) (node (lf 33538930286643) (lf 9298140877041540218896) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 8855419057754612645974) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 8560199054298754662412) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 1044942872938086468) (lf 14161191059)) (node (lf 8120639513) (lf 1135030259721961496) (lf 8120639513) (lf 8120639513)) (node (lf 1892547) (lf 14965768228) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 936859783100186644) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 8265069182209072152622) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 122607895281720) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 107758314094628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3539313) (lf 7305793452179133595690) (lf 1335443)) (node (lf 10994736881380318601250) (lf 927820693310210064) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 132506252353741) (lf 1135024762163740736) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443547829) (lf 1099005867393450088) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537246859) (lf 107214463729688) (lf 9003056044246666379320) (lf 10537246859)) (node (lf 33538661720085) (lf 918829986595848216) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 1004393985764278284) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 828743699055018004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626131) (lf 981880387217866798) (lf 9003056051943247773766) (lf 99516339626131)) (node (lf 855786745484361882) (lf 837755297430192156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564549) (lf 12818546724) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 1098959680724369428) (lf 3293453) (lf 3293453))) (node (node (lf 221199) (lf 119857706909760) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 927840484519837748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 14966161468) (lf 7584211047) (lf 7584211047)) (node (lf 3260741) (lf 1098989367538040868) (lf 3260741) (lf 3260741)))) (node (node (node (lf 107762072780933) (lf 3416479) (lf 1044932977064640562) (lf 107762072780933)) (node (lf 11745452199) (lf 810727102596153360) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1008919572671742024) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 76973061996556) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 123158389325848) (lf 13959397436) (lf 5301723147)) (node (lf 101717107957927) (lf 1135007169977434136) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1004393986301149204) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 981891933230809140) (lf 1098993771758911570) (lf 14429642887)) (node (lf 11658900734477227950108) (lf 981870486714122268) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638257831) (lf 882810541465698342) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 945849385739436068) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 136352529055816) (lf 2214830105) (lf 2214830105)) (node (lf 120410416455883) (lf 9150566944242804670516) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171752) (lf 1004413780866187334) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457359) (lf 765703200144965670) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204807) (lf 79167186206736) (lf 114361557811256) (lf 204807)) (node (lf 63225878470707) (lf 927820693310603280) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 9298122895628379537484) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 909804095509331980) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214731789) (lf 89620667236380) (lf 891820485607211076) (lf 2214731789)) (node (lf 66524279136309) (lf 136347495497752) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564843680) (lf 81370236551188) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105473) (lf 891794094777925652) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 122606955757610) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309867) (lf 101161244229668) (lf 3309867) (lf 3309867))) (node (node (lf 319523) (lf 1135020366734786638) (lf 319523) (lf 319523)) (node (lf 51132458639373) (lf 9150503894947532996662) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332435) (lf 1044957722653294666) (lf 8255332435) (lf 8255332435)) (node (lf 3490139) (lf 7453313359374526644262) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1044949473900167206) (lf 1106053)) (node (lf 7046750245) (lf 1135039058432458864) (lf 7046750245) (lf 7046750245)) (node (lf 114912858267791) (lf 119852807815232) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028083) (lf 1099000918718709842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 945870283305795640) (lf 13624369291)) (node (lf 33538661834789) (lf 819740897712504856) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033349713947) (lf 9298276025712291807322) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 1044949472155336716) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 878301994572759086) (lf 8560199086184591867974) (lf 14161436819)) (node (lf 136351858475188) (lf 783712101364776988) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 108864469516324) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 9002920916466635718676) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 1080966176089964602) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 819754092523339828) (lf 56630687883271) (lf 56630687883271)) (node (lf 1126030764498567338) (lf 122607895412792) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326269) (lf 909835981346619428) (lf 3326269) (lf 3326269)))) (node (node (node (lf 172037) (lf 3342709) (lf 936857585553293354) (lf 172037)) (node (lf 11745452171) (lf 1080943082922508304) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898670284) (lf 1117024657037197376) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147479) (lf 936830095748923404) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 10939269144) (lf 114362363183164) (lf 112710479126669)) (node (lf 101716973740181) (lf 837768490630152216) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057741) (lf 114358605307916) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946164) (lf 909808493555646484) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10537312389) (lf 1116988376039227438) (lf 114362766164042) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 9150422815860589019164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 127550328922148) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 91263491948580) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 131952334995520) (lf 1319063) (lf 1319063)) (node (lf 7047028807) (lf 1116991671687970868) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 909834883244310596) (lf 7449927727) (lf 7449927727)) (node (lf 3211591) (lf 13959528484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3539325) (lf 8560172053591711318066) (lf 581639)) (node (lf 8781505959233624260750) (lf 819734301314039824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1008926169741606984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 8560036924712169029644) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956875) (lf 138551552344088) (lf 115454895603772) (lf 9731956875)) (node (lf 135802102669479) (lf 1135009369000722456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 81368088805396) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 801722103706828820) (lf 2105535) (lf 2105535))) (node (node (lf 2214797333) (lf 1116991674574110772) (lf 127557308350568) (lf 2214797333)) (node (lf 516151) (lf 1134992876326420508) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 122609506500646) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 97860561813540) (lf 3473695) (lf 3473695))) (node (node (lf 2214797329) (lf 963882483530252364) (lf 2214797329) (lf 2214797329)) (node (lf 8043708269824413548682) (lf 9298167918430513791028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192074449) (lf 108858027245638) (lf 132507192074449) (lf 132507192074449)) (node (lf 3195219) (lf 765703202292449318) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4899151889) (lf 734172510832263184) (lf 1098979471933276216) (lf 4899151889)) (node (lf 92487031301390908245950482) (lf 1080943082922901520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 9298167931624653324364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018041) (lf 76973062193164) (lf 17249018041) (lf 17249018041))) (node (node (lf 14027071633) (lf 927831143905607708) (lf 8560199085085080240196) (lf 14027071633)) (node (lf 3825655833) (lf 981896874993221656) (lf 3825655833) (lf 3825655833)) (node (lf 876647) (lf 1044957719029415956) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 81370034962452) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 1004410480989077554) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522863) (lf 107756703416356) (lf 3522863) (lf 3522863))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 114912724082829) (lf 1080966172667019322) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846332147) (lf 115462680338514) (lf 16846332147) (lf 16846332147)) (node (lf 3277149) (lf 8560118003799113007142) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1044926379995136038) (lf 1597573)) (node (lf 466981) (lf 702640708586242064) (lf 466981) (lf 466981)) (node (lf 8781650092566125265038) (lf 138546787188800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028069) (lf 7248535644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42333143965709) (lf 1080971122617221136) (lf 1098992670636671032) (lf 42333143965709)) (node (lf 64324987412517) (lf 918820090991050776) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 122605479125012) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8560235083095773691916) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496389) (lf 95668450951214) (lf 1044949476047650886) (lf 15944596496389)) (node (lf 33539064487979) (lf 7527082315773431414812) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 111057050353700) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 114359142285332) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1135009371618508858) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821732469624815622) (lf 837768491032854580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630988) (lf 122608834625596) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440961) (lf 1044943972181000228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 1044949474168602666) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 6862891436130552741904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 963882476215304264) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130803) (lf 828739301008506892) (lf 16712130803) (lf 16712130803))) (node (node (lf 13758472325) (lf 112155286593560) (lf 1098986069003108412) (lf 13758472325)) (node (lf 101167217918100) (lf 1008905279020367896) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861196) (lf 1044940126306500620) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17181942004) (lf 1044916484390027284) (lf 17181942004) (lf 17181942004))) (node (node (lf 3691192343) (lf 837768497676632116) (lf 9002956974950468698186) (lf 3691192343)) (node (lf 33539064504349) (lf 981870486714056732) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 14966161444) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 91265639432228) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 138549404860480) (lf 1269911) (lf 1269911)) (node (lf 58829979623499) (lf 1116991671688036404) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 107758515617860) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 115455969345572) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8560199075189475590194) (lf 11208351879)) (node (lf 1974417) (lf 837748700360425488) (lf 1974417) (lf 1974417)) (node (lf 16443400389) (lf 1135030259721961544) (lf 16443400389) (lf 16443400389)) (node (lf 13872528070710259417144) (lf 7231952416195958210572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222795) (lf 878300893853155356) (lf 7248511036) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 131948912050200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 70925010313249) (lf 891794096455729172) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056383) (lf 828743699323617300) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 1135014320561684532) (lf 115455969427538) (lf 3959660571)) (node (lf 1564847) (lf 8265060165114212745244) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 105014501277734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 114361155076132) (lf 3227941) (lf 3227941))) (node (node (lf 6509830161) (lf 1080976073842098252) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 837769591081353270) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 108858899685446) (lf 17248952553) (lf 17248952553)) (node (lf 3342675) (lf 7231925408891845099558) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 878300893047848976) (lf 882806688208945208) (lf 1138699)) (node (lf 133603213615283) (lf 7896125277042280857616) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430036119) (lf 8265105228598277226574) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 882782498953134092) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 981870486713819164) (lf 114362363379780) (lf 5570207763)) (node (lf 35737953542169) (lf 1135019264605519896) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 105014500835364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 7453367392674450538516) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537319477269) (lf 1135007172595253302) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940561512800755778) (lf 837765192497971246) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136355549880548) (lf 1099000916571226162) (lf 136355549880548) (lf 136355549880548)) (node (lf 3309875) (lf 115454224334884) (lf 3309875) (lf 3309875))) (node (node (lf 3691372583) (lf 1135024766928781398) (lf 3691372583) (lf 3691372583)) (node (lf 936861435992506508) (lf 1008908577555415098) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846315731) (lf 127557309030504) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 909818389160493094) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1098969576328626214) (lf 90117)) (node (lf 819750800901554310) (lf 1135026965952036954) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028197556295) (lf 8265069188806141919290) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 134155385569396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033517067) (lf 89619861930000) (lf 891813887463702584) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 8855401004873196158992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2040033) (lf 8855446074954330406990) (lf 2040033) (lf 2040033)) (node (lf 8255135803) (lf 8560181039900245147660) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 9002956971651933814852) (lf 10134659219)) (node (lf 4362543129) (lf 1008926169741606936) (lf 4362543129) (lf 4362543129)) (node (lf 1876131) (lf 122607492284452) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 7453376399873705295892) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569877) (lf 107214866546746) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369609413) (lf 918829986596061230) (lf 15369609413) (lf 15369609413)) (node (lf 8255266891) (lf 1004413779926663224) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 891820483057057828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3457393) (lf 828755793951522858) (lf 1204363)) (node (lf 1400875) (lf 79169132363792) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 1135019264605519936) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114357) (lf 127558314983528) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887797112474035109892) (lf 107212852920344) (lf 101162318266424) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 1134992876326060056) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 105012755988492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1098955282677858316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836929063844724740) (lf 927848737299611694) (lf 108858899660870) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 9297969746852769595420) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 115455096930340) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 81371108966420) (lf 3195149) (lf 3195149))) (node (node (lf 270363) (lf 113260637044800) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 9297996781644673400884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314358860) (lf 127556167467068) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178821) (lf 111056849027108) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8560118010396182773810) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 9297861653864642740240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470404365078690807826) (lf 1135019264605519944) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 945832893064970252) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 117658683621400) (lf 1044946171204288572) (lf 3154255887)) (node (lf 1499191) (lf 918834384642424856) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441746460) (lf 122605478903828) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1007711) (lf 747678908178284564) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 927848737702264884) (lf 1098989367538319434) (lf 12282159251)) (node (lf 68723839311901) (lf 918820090991411228) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 1004400584578973734) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 93462515236900) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 119859854393416) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 9298077846437966217268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 107759388057668) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 127550597431332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 891803995751956615) (lf 13086818339) (lf 1098976173398786098) (lf 891803995751956615)) (node (lf 32439150206995) (lf 1116971880478670864) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007189) (lf 8265069198701746569292) (lf 2007189) (lf 2007189)) (node (lf 16712130745) (lf 828739304498331660) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842263877932630150) (lf 89620667170844) (lf 936857587298123844) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 119852807815192) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337444088922144) (lf 122609506353172) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958079) (lf 8560117993903508357140) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 107214598111286) (lf 1099005860212703324) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9150566931048665137180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 122606687453222) (lf 8121098345) (lf 8121098345)) (node (lf 3162411) (lf 882806686598234148) (lf 3162411) (lf 3162411))) (node (node (lf 123156108116112) (lf 1008919577168183374) (lf 123156108116112) (lf 123156108116112)) (node (lf 51132458688525) (lf 1135007169977516086) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 111057050501194) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 9002812839971183280166) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 9002893904764476096550) (lf 155659)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300615) (lf 112155286896704) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724918087124272316468) (lf 1044957723190165586) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624254603) (lf 927831143100301328) (lf 909828285973217336) (lf 13624254603)) (node (lf 31339638579237) (lf 9298167898639304491024) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 9298140915524447191126) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 909804097791148044) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 9003056050843736145988) (lf 12013723795)) (node (lf 136901614297269) (lf 1135039055815114776) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 107764957872164) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281824) (lf 909808494763917332) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 85837127663781805736280084) (lf 981891933633462330) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 9298086850338686091310) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 1044940129259290680) (lf 16846250187) (lf 16846250187)) (node (lf 3178813) (lf 1044942872669356068) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597587) (lf 3178869) (lf 936856486041649194) (lf 1597587)) (node (lf 10994736874783047434250) (lf 963849490866044944) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085556881) (lf 1135026961187029056) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298276040563618513076) (lf 134155384815724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13758472331) (lf 100066497314840) (lf 1098979471933669432) (lf 13758472331)) (node (lf 64325524299813) (lf 1116988373152940056) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605901) (lf 882782499154460684) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 81367887282196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312403) (lf 1008901984982138926) (lf 945870284513755210) (lf 10537312403)) (node (lf 1126004372998078634) (lf 7527109337371195686940) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564517) (lf 6376095780) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 765703198936973348) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 119859854393408) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 981883680853590068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 134155384815676) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 115462680231972) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1098976173398392882) (lf 1105927)) (node (lf 11745419407) (lf 8264952072126085890064) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 981902372551442504) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1098955282677268492) (lf 2039929) (lf 2039929))) (node (node (lf 3154239495) (lf 131954482479128) (lf 127557308317756) (lf 3154239495)) (node (lf 101717107957911) (lf 102258876825624) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 801722103908155412) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 801722101559345172) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 1008913530995081268) (lf 127557308317788) (lf 14429905047)) (node (lf 11658900736126696718364) (lf 1008892084880998428) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911047) (lf 882796792805621798) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 93464662720548) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 138549404860488) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 9298140896832749518900) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 114362497622086) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490127) (lf 7231889380094826070054) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4899151879) (lf 89619861536784) (lf 101161244262456) (lf 4899151879)) (node (lf 63225610002451) (lf 963849490866438160) (lf 63225610002451) (lf 63225610002451)) (node (lf 65426781003847) (lf 8265123241897275113548) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 114358605021196) (lf 16712114361) (lf 16712114361))) (node (node (lf 1224996691971784716) (lf 107212853280796) (lf 9002902928456405270596) (lf 1224996691971784716)) (node (lf 4362543159) (lf 138546787188760) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 122605479362580) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 909808493555843092) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 981884785264377910) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 1044940128319766570) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 1044936275599491108) (lf 3326251) (lf 3326251))) (node (node (lf 352291) (lf 1135020368882270286) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 102259413745722) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 111057922941002) (lf 8255332403) (lf 8255332403)) (node (lf 3539291) (lf 936849888703348774) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 114360350244902) (lf 1138821)) (node (lf 466983) (lf 1135039060579942512) (lf 466983) (lf 466983)) (node (lf 8781650092566125297862) (lf 123151745351744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114419) (lf 127556167467100) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 981891930814890000) (lf 114361558073400) (lf 13624500363)) (node (lf 33538661834773) (lf 837755296490422296) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 9150666047623862812768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 114358605414412) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 837765199141748782) (lf 909835983628353606) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 6862999529118679597084) (lf 16644513974) (lf 16644513974)) (node (lf 1990851) (lf 108858027065380) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 945870280889876500) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1080971125435793466) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 819754093060210740) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930667) (lf 1098979471933562936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 114362497417252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3252619) (lf 8560181056392919564330) (lf 303109)) (node (lf 15772016811) (lf 1116971880478343184) (lf 15772016811) (lf 15772016811)) (node (lf 1008921229322190992) (lf 1135039055815114816) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758505101) (lf 13086752792) (lf 107758314094652) (lf 13758505101)) (node (lf 134702591025331) (lf 98960341893144) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555702301) (lf 945832893937762316) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468946164) (lf 114359141695508) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12147990677) (lf 1116999921649516590) (lf 1098992671844630602) (lf 12147990677)) (node (lf 35738222026805) (lf 9297996768450533867548) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 127558314950692) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 882796790993436708) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 131954482479168) (lf 1319055) (lf 1319055)) (node (lf 7047028805) (lf 1135006070465888308) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 1004413780731969604) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 134154378182692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 9002893911361545863218) (lf 2617368583)) (node (lf 1433745) (lf 819734301850910736) (lf 1433745) (lf 1433745)) (node (lf 1728709) (lf 1135026961187029064) (lf 1728709) (lf 1728709)) (node (lf 113643749955258445950943288) (lf 765688906493804556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 1044950569250865212) (lf 9731956871)) (node (lf 100617327796375) (lf 4832362520) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 122605479100436) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 8560090972305744085012) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 1116991671687995444) (lf 1099005866386817128) (lf 3825410069)) (node (lf 516143) (lf 7600977378459460927516) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 945860936248999974) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 882803388063301668) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 981896882039767116) (lf 4362346521) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 9150666023434607001652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194345) (lf 122608834805830) (lf 16175194345) (lf 16175194345)) (node (lf 3227987) (lf 8560054953404329705510) (lf 3227987) (lf 3227987)))) (node (node (node (lf 598033) (lf 878287698908119056) (lf 7305793459875714990136) (lf 598033)) (node (lf 92487031319405306755432466) (lf 1116971880478736400) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 9150666036628746534988) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712016057) (lf 7305793435686459179020) (lf 16712016057) (lf 16712016057))) (node (node (lf 936836693155233932) (lf 927848736091652124) (lf 909834884116725828) (lf 936836693155233932)) (node (lf 8120639543) (lf 1008918473160097816) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 81371108990996) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1044916484390223892) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 9150395804158429397038) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 1004411580500721714) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 108856349261860) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1116994970222854202) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 122609641062482) (lf 16443662515) (lf 16443662515)) (node (lf 3293533) (lf 828753598149492774) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 91266713616422) (lf 1138823)) (node (lf 7046897701) (lf 783705503086870544) (lf 7046897701) (lf 7046897701)) (node (lf 8781650092016033906830) (lf 981896874993221696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 14966161500) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887580933094851559428) (lf 1116999919636250640) (lf 945857082992246840) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 981870486713761816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126021967331868874) (lf 122606687084582) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019293) (lf 1044912086343974924) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29139004497941) (lf 107214061240366) (lf 114362497728582) (lf 29139004497941)) (node (lf 67623924949035) (lf 8043591149838238384156) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 122609103093796) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1098992668220751892) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 10939334720) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768159698950) (lf 837768491569725492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 13959422012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 108858899480612) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 828760191998033970) (lf 4630618117)) (node (lf 1400973) (lf 702640711002193936) (lf 1400973) (lf 1400973)) (node (lf 1080987069898653840) (lf 981896874993221704) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130791) (lf 76969840771084) (lf 16712130791) (lf 16712130791))) (node (node (lf 13758603405) (lf 112161125400600) (lf 114362497417276) (lf 13758603405)) (node (lf 134152768102578) (lf 1116991671687872536) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406604316) (lf 1044957718492545036) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056887) (lf 81371108507668) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 98966985769012) (lf 1044946171204436042) (lf 5838675991)) (node (lf 68723570860085) (lf 1008892084880932892) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 134148203995172) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1044926379994693668) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 138551552344128) (lf 1269903) (lf 1269903)) (node (lf 50032947060747) (lf 1135006070465953844) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943823) (lf 122608700588100) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 1098993765584617508) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 114361155420210) (lf 13355835527)) (node (lf 16107552912) (lf 9297996761853464100880) (lf 16107552912) (lf 16107552912)) (node (lf 14161584277) (lf 1117024657037197384) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710125199416) (lf 7453313345080875483148) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 134148203970620) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 136347495432216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922204) (lf 1004411578487455764) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023663) (lf 7231952420594004721684) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 837769597188259894) (lf 1098993765584699474) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 9298077833243826683932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161895) (lf 122606687322150) (lf 7584161895) (lf 7584161895)) (node (lf 3260709) (lf 1044932977064558628) (lf 3260709) (lf 3260709))) (node (node (lf 6510092321) (lf 1117004870861127756) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688581) (lf 7527109351664846848054) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175145169) (lf 1099000917913403462) (lf 16175145169) (lf 16175145169)) (node (lf 3359063) (lf 7453286337776762372134) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885787659) (lf 878301992559493136) (lf 8560172056890246201400) (lf 2885787659)) (node (lf 102816619585683) (lf 8265060158517142978576) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 8855401038958056620110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 8560172032700990390284) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 981874339434151964) (lf 1044949475913433156) (lf 5570224147)) (node (lf 66524816023605) (lf 963883575726948376) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 122606686879780) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 936856484565254164) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521685) (lf 1135014320695902262) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953832472922519257092) (lf 837765193034842158) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925227) (lf 122607895019576) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 6174507044) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 1008926174237950042) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362968260748) (lf 1080966172667084858) (lf 114362968260748) (lf 114362968260748)) (node (lf 16846315699) (lf 127558315802728) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 114360349851686) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 936856485773213734) (lf 155653)) (node (lf 1035927981531652258) (lf 1080987066810892384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 43435743043599) (lf 9298167921729048674362) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 115455097012306) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9597722763) (lf 107212047974416) (lf 8560181064089500958776) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 9298122862643030704144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644833494) (lf 9150593980134220103758) (lf 16644833494) (lf 16644833494)) (node (lf 16980599027) (lf 936859782563315724) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1116982328255512604) (lf 1044942872669552708) (lf 10403094675)) (node (lf 8120705081) (lf 1135026961187029016) (lf 8120705081) (lf 8120705081)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 8560181044298291658772) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569869) (lf 918836589504331834) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758931077) (lf 1008901980485648430) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 122609506648120) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 909834881834975268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1044928579018129450) (lf 1335435)) (node (lf 32438747488267) (lf 79169669234704) (lf 32438747488267) (lf 32438747488267)) (node (lf 123709085573265) (lf 1008919572671742016) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549861) (lf 1099005865245966440) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797112474236461060) (lf 95668450738200) (lf 1098979471933538360) (lf 9887797112474236461060)) (node (lf 64325255864357) (lf 95661806960664) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817037) (lf 76972189581324) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 747678904554389524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836931262867980292) (lf 963865988708352046) (lf 1098987168514932806) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 819740898920677404) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 122609640030244) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 1044916484659019796) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 113262784528448) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 98960878862388) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 127558314950716) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 1044946171204288548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 9002839868166017318962) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 783705504831881232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 963883575726948424) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 76971988254732) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 117660831105048) (lf 111057922768956) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 927841584031383576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 860278798225293332) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 8560036929110215540756) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 963877534721294388) (lf 115462680313938) (lf 14429642899)) (node (lf 68723570810909) (lf 927827290380369948) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 860288695038050342) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 909820588183601188) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 123158389325896) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 9150512901047276126260) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084186217) (lf 122608700719172) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408207) (lf 1099005860212703268) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1677860871) (lf 123158389325859) (lf 882806686598266936) (lf 1677860871)) (node (lf 63225878454323) (lf 1134986279256588304) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443285653) (lf 8043744298613848326220) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283625) (lf 9002839847275296391180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187857) (lf 107212853215260) (lf 7748524331441874059332) (lf 1187857)) (node (lf 3825655861) (lf 123151745351704) (lf 3825655861) (lf 3825655861)) (node (lf 17248821457) (lf 945837291984273428) (lf 17248821457) (lf 17248821457)) (node (lf 1827007) (lf 828743702544842772) (lf 1827007) (lf 1827007))) (node (node (lf 14698127515) (lf 918834390481076278) (lf 1099005860212736104) (lf 14698127515)) (node (lf 1597507) (lf 9298140883638609985564) (lf 1597507) (lf 1597507)) (node (lf 7584161865) (lf 1098983323579875366) (lf 7584161865) (lf 7584161865)) (node (lf 3244331) (lf 891813885987192868) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1008919579315667022) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 918834384642572342) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 122609103241290) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 828753594928267302) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3539303) (lf 909818390368567334) (lf 286739)) (node (lf 3825524773) (lf 1135030264486920288) (lf 3825524773) (lf 3825524773)) (node (lf 131405666967755) (lf 113254932742208) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798452) (lf 115455969452114) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476787339) (lf 927848735286345744) (lf 909828287046959160) (lf 11476787339)) (node (lf 31339638579221) (lf 783712100156669976) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 9150593986731289870426) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 9002920912068589207564) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 810743601377476654) (lf 1098986069003436100) (lf 12013756563)) (node (lf 12416630964) (lf 1135043453861691416) (lf 12416630964) (lf 12416630964)) (node (lf 1990891) (lf 107758515421220) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8560199058696801173524) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 9298167915131978907694) (lf 56630151028807) (lf 56630151028807)) (node (lf 16846250155) (lf 1044936275599810616) (lf 16846250155) (lf 16846250155)) (node (lf 3244349) (lf 107759387836452) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 8560172049193664806954) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 981863889643962384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178579089) (lf 1080987063388209216) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 666609713080860684) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 107214597963800) (lf 891820483057057852) (lf 86321394720901)) (node (lf 64325524299797) (lf 1135002771930857496) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398229021) (lf 1004410478438940684) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 882786895388770324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12147925139) (lf 1008913530592428078) (lf 114362766032970) (lf 12147925139)) (node (lf 1126004372998078618) (lf 8264979100320919928860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 14966030372) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 801731996492808228) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614215221262) (lf 123156241842240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 1008905279020466228) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 13959397412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 122887) (lf 3473789) (lf 7305793456577180106802) (lf 122887)) (node (lf 16040452263) (lf 9150395787665754980368) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 1080981565829988424) (lf 16309248211) (lf 16309248211)) (node (lf 66528440393833) (lf 6789149493632830849036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723143) (lf 136350381572120) (lf 13959528508) (lf 5301723143)) (node (lf 135802102669491) (lf 918836583665713176) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 963870385950048390) (lf 1080971125033140276) (lf 13959528540) (lf 963870385950048390)) (node (lf 532543) (lf 1080949679992668188) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 1004410480183771174) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1044928579017981988) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 138551552344136) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 8855446060660679245876) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 945864779774967878) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 7453250308979743342630) (lf 3539279) (lf 3539279)))) (node (node (node (lf 139269) (lf 79169333690384) (lf 1044936275599523896) (lf 139269)) (node (lf 63225878437907) (lf 981863889644355600) (lf 63225878437907) (lf 63225878437907)) (node (lf 47834326425623) (lf 9298140910026889052236) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018089) (lf 76971988451340) (lf 17249018089) (lf 17249018089))) (node (node (lf 14026940559) (lf 918823944650850332) (lf 936859786321412164) (lf 14026940559)) (node (lf 35737953558553) (lf 927853678659469336) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 1044940126843371540) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 114359141892116) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 93465736896554) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 101162317971492) (lf 3359023) (lf 3359023))) (node (node (lf 417827) (lf 981902377450422358) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 918836583665762362) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 122609103372362) (lf 7718199347) (lf 7718199347)) (node (lf 3178845) (lf 7748461264554416341030) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1098992669428711462) (lf 1204357)) (node (lf 7046897703) (lf 1135043456478969976) (lf 7046897703) (lf 7046897703)) (node (lf 8191291231262545068174) (lf 131948912115776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 127550328922204) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7453250302387237781643) (lf 1008895936393117712) (lf 1044949475108126776) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 85766202163224) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 9298276029010826690656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1098992667683880972) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 95668450885678) (lf 945870284245319750) (lf 1220629)) (node (lf 16644513972) (lf 810733699129049116) (lf 16644513972) (lf 16644513972)) (node (lf 1990819) (lf 122608834625572) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 114359142154260) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 1116994973108994106) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 9150404814656219037748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 1099000916973879352) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 945864778902454308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3375481) (lf 936859784576581674) (lf 565253)) (node (lf 12550758539) (lf 1134986279256260624) (lf 12550758539) (lf 12550758539)) (node (lf 1080978823360118928) (lf 1135043453861691456) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 747674506507878412) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246853) (lf 10939334680) (lf 1044942872669356092) (lf 10537246853)) (node (lf 134702322573461) (lf 98960878764056) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 76972190040076) (lf 68725987057693) (lf 68725987057693)) (node (lf 17181942010) (lf 945837291111481364) (lf 17181942010) (lf 17181942010))) (node (node (lf 810733704834072708) (lf 1135002774548742190) (lf 945866978596896842) (lf 810733704834072708)) (node (lf 35738222026781) (lf 85766739329052) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155989721284) (lf 12818677796) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178773) (lf 114360349671460) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 136350381572160) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 918833285130944564) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 114362363404356) (lf 16175194347) (lf 16175194347)) (node (lf 3293511) (lf 115454895603748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 8560181060790966075442) (lf 4764917767)) (node (lf 1974447) (lf 9150404794865009737744) (lf 1974447) (lf 1974447)) (node (lf 2007251) (lf 1080987063388209224) (lf 2007251) (lf 2007251)) (node (lf 13872528070710259515448) (lf 801717703512834060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745239183) (lf 878297595318222876) (lf 1098993765584617532) (lf 11745239183)) (node (lf 135801968418983) (lf 112155286831128) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 882786897200971796) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 801722104780570644) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598996) (lf 1116999922052169780) (lf 134154378182764) (lf 10330428900450345598996)) (node (lf 1564859) (lf 7896125283639350624284) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 945847187588923430) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 891810587452260388) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 1008918477656555596) (lf 6509830169) (lf 6509830169)) (node (lf 8634058123378647646346) (lf 9298239976024551850036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194321) (lf 1044943978019749958) (lf 16175194321) (lf 16175194321)) (node (lf 3277139) (lf 765703203366191142) (lf 3277139) (lf 3277139)))) (node (node (node (lf 598041) (lf 783715955024183312) (lf 7453367412465659838520) (lf 598041)) (node (lf 102816619602099) (lf 1134986279256653840) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134471) (lf 9298239989218691383372) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812360888) (lf 7453367388276404027404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 963859940924637212) (lf 9002920942854914785348) (lf 1204243)) (node (lf 66524279136281) (lf 1080976068271767576) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 122605479493652) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1098959680723976212) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 1080971125167358006) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 1044940128856637490) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227955) (lf 111055640952868) (lf 3227955) (lf 3227955))) (node (node (lf 10773348927598900822020) (lf 1117010368419266646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724033677) (lf 1135009369000771642) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 13959422044) (lf 16577880275) (lf 16577880275)) (node (lf 3342685) (lf 9002839861568947552294) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1098969576328888358) (lf 1204359)) (node (lf 860197) (lf 810727101253746704) (lf 860197) (lf 860197)) (node (lf 123709085573325) (lf 1008918473160097856) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104933028021) (lf 134155384815708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000833945388945089052676) (lf 1134996725959720976) (lf 8560235107285029503032) (lf 81000833945388945089052676)) (node (lf 33538930286629) (lf 1008892084880637976) (lf 33538930286629) (lf 33538930286629)) (node (lf 999919527894007962) (lf 122609103093823) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889492573) (lf 76973062455308) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 83417800140907063963435012) (lf 918829992434565166) (lf 1098992671576195142) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 8264952078723155656732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 13960208420) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 945837291782946836) (lf 3326211) (lf 3326211))) (node (node (lf 87971467575436) (lf 13086818368) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023109831) (lf 7527109350565335220276) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144652) (lf 6376095804) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506497) (lf 1098987168514752548) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7231952437086679138354) (lf 2483200005)) (node (lf 1392780) (lf 702640711539064848) (lf 1392780) (lf 1392780)) (node (lf 1728595) (lf 1008918473160097864) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 882782497342259212) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 112155286855704) (lf 1044943972181000252) (lf 7526974222789667537028)) (node (lf 1098979476296319124) (lf 1135006070465789976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 76973062479884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 1098959680723779604) (lf 1056879) (lf 1056879))) (node (node (lf 5838659603) (lf 107214463828020) (lf 111057922916426) (lf 5838659603)) (node (lf 68723570860061) (lf 1080949679992602652) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 134155384815652) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 91266713174052) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 112163272884296) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 8043699249423435006004) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 1044942878508122180) (lf 16040714415) (lf 16040714415)) (node (lf 3260747) (lf 127550328897572) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208417415) (lf 89619861889040) (lf 1044949474705473586) (lf 11208417415)) (node (lf 1466419) (lf 79169669562384) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 1135039055815114824) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554793) (lf 936849886958518284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 127550597431356) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 138546787123224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348640) (lf 909808494965243924) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023647) (lf 7305739396888977145876) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 100066497396790) (lf 1044950569519480914) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 7896134290838605381660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 1044957720237375526) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 97863783039012) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 1135019267223158860) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 100060390490166) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952529) (lf 122609506795594) (lf 17248952529) (lf 17248952529)) (node (lf 3424599) (lf 936846590168416294) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033271307) (lf 837759150552727568) (lf 882806689282687032) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 9150503874056812068880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843415) (lf 9298122896727891165262) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 882782500026875916) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422773267) (lf 981891931620196380) (lf 114362363510852) (lf 3422773267)) (node (lf 3825639449) (lf 1008919572671741976) (lf 3825639449) (lf 3825639449)) (node (lf 1925349) (lf 105014769303588) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 882786896999645204) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129505521677) (lf 102265520652346) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 95662343979054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742795) (lf 882806688410271800) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 127550328635428) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 1008926176385433690) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713499443340) (lf 1135009369000837178) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 13959528543) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 91265639612454) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 8560172046994641551398) (lf 90119)) (node (lf 1035923583015338118) (lf 1080987068958376032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339945998) (lf 9298239979323086733370) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676557187077582389300) (lf 1044950575089516626) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403029131) (lf 918823943845543952) (lf 891813888537444408) (lf 10403029131)) (node (lf 1482805) (lf 8265123208911926280208) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 909804096717406220) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1116999920441557020) (lf 107759388033092) (lf 12013707411)) (node (lf 66524816023577) (lf 1080987063388209176) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 122607894986788) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 9002902902068126203924) (lf 17249018081) (lf 17249018081))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026932878448541828) (lf 8265060175009817395246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 1004418177973239864) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 114362363183140) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3506545) (lf 1098971775351881770) (lf 1597579)) (node (lf 58827831894059) (lf 918813493921251344) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595473) (lf 1135020364117164096) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549813) (lf 1099005860212703327) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321394720907) (lf 107214061027352) (lf 1044936275868319800) (lf 86321394720907)) (node (lf 64325255864341) (lf 95662343831576) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 122604942032908) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 801722100888141844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182836931263069331460) (lf 963877534318641198) (lf 1044943972449714246) (lf 10182836931263069331460)) (node (lf 138001260044443) (lf 837755296893321244) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 6174531620) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 9003056024455457079316) (lf 3260685) (lf 3260685))) (node (node (lf 270351) (lf 117660831105088) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 918833285130879028) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 7248535612) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 111057922768932) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 114361155158066) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 810727102059282448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 981897974504865864) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 1044912086343516172) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 119859854393368) (lf 115462680231996) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 1116992771199516696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 747678908379611156) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 8560054943508725055508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 981883685752750132) (lf 1044950576230367314) (lf 12282159239)) (node (lf 11658900736126696767540) (lf 963856087936204828) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15638257863) (lf 105014501015590) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 114360618139684) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 131954482479176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 8265123228703135580212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 1099000917779185732) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440975) (lf 134148204101668) (lf 3440975) (lf 3440975)))) (node (node (node (lf 139271) (lf 123156241842243) (lf 891813885987225656) (lf 139271)) (node (lf 32439284424723) (lf 918813493921644560) (lf 32439284424723) (lf 32439284424723)) (node (lf 134154513055892) (lf 8265105227498765598796) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712114409) (lf 882782497342455820) (lf 16712114409) (lf 16712114409))) (node (node (lf 1140973581) (lf 85766739091484) (lf 891820484533469252) (lf 1140973581)) (node (lf 31339772813337) (lf 131948912115736) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101206689) (lf 1004418175557320724) (lf 15101206689) (lf 15101206689)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 918841538581725238) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 9150593952646429409308) (lf 565315) (lf 565315)) (node (lf 8121032777) (lf 1099000915765919782) (lf 8121032777) (lf 8121032777)) (node (lf 3260715) (lf 114361557778468) (lf 3260715) (lf 3260715))) (node (node (lf 303139) (lf 1117005970372755534) (lf 303139) (lf 303139)) (node (lf 59929625468997) (lf 8265060179407863906358) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 1044946177043005514) (lf 7986896947) (lf 7986896947)) (node (lf 3440987) (lf 7231952430489609371686) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 909818391442309158) (lf 77978150488493595035746308)) (node (lf 319525) (lf 1117024662070427760) (lf 319525) (lf 319525)) (node (lf 131405666967751) (lf 117653516124224) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250566708) (lf 122609640243282) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 9002920936257845018680) (lf 11476885643)) (node (lf 64325255864371) (lf 810733698323546136) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 9298167939321234718810) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 114358605283340) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 819750800632234030) (lf 909835982554611782) (lf 14161240211)) (node (lf 136351858475188) (lf 6641611578635998052380) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 122608700391460) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 909808495837659156) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 1008913531397734458) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834057990151) (lf 6863008549512073887796) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1044957721445335096) (lf 15772246187) (lf 15772246187)) (node (lf 3277117) (lf 1098986069003108388) (lf 3277117) (lf 3277117)))) (node (node (node (lf 106501) (lf 3309941) (lf 9002893906963499352106) (lf 106501)) (node (lf 12550791339) (lf 1008885487810838544) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353681) (lf 1135030259721961536) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 6789068428839538032652) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537279629) (lf 107214866432024) (lf 909834881834975292) (lf 10537279629)) (node (lf 64324987297813) (lf 819754091852234776) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 1004413776973873164) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946164) (lf 891794094777729044) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 99516339626117) (lf 1080959579020197934) (lf 1044949476316086346) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 8855274910680699322396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443580645) (lf 127556167467044) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 828753594659684388) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 123158389325888) (lf 1319067) (lf 1319067)) (node (lf 4899528773) (lf 1080962874132135988) (lf 4899528773) (lf 4899528773)) (node (lf 7449960527) (lf 1004411581708681284) (lf 7449960527) (lf 7449960527)) (node (lf 3162439) (lf 127557308317732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3506557) (lf 936856486578520114) (lf 319495)) (node (lf 96218744414351) (lf 9297969740255699828752) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 1135024762163740744) (lf 14698569875) (lf 14698569875)) (node (lf 70926621122665) (lf 747674507984289804) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301985295) (lf 136352529055768) (lf 134154378182716) (lf 5301985295)) (node (lf 101717107859607) (lf 1116994970222805016) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 1004403881905946644) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 936846588960456724) (lf 2105567) (lf 2105567))) (node (node (lf 1677910037) (lf 1116991671687872547) (lf 134154378182748) (lf 1677910037)) (node (lf 516155) (lf 1116978477548503068) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004413778718703654) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 828760191729549348) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 927853686511222860) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478226456770) (lf 9150593965840568942644) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200706664) (lf 1004418178912763974) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162451) (lf 936842192121839654) (lf 3162451) (lf 3162451)))) (node (node (node (lf 204817) (lf 107212047581200) (lf 101162318004280) (lf 204817)) (node (lf 92487031319406406334308386) (lf 1008885487811231760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672326) (lf 8855446073854818779212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185273) (lf 1044912086343712780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940557) (lf 918841536836894748) (lf 909834883042984004) (lf 14026940557)) (node (lf 66524816023607) (lf 963882476215304216) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 1044916484390510612) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 945837291111677972) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 810743594733699118) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 1004403883919212594) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 1098979471933243428) (lf 3506479) (lf 3506479))) (node (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 1008908577555349562) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 1099000918181838922) (lf 16577896691) (lf 16577896691)) (node (lf 3244381) (lf 828753597075750950) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 945847188461338662) (lf 1335429)) (node (lf 860199) (lf 1135043458626453624) (lf 860199) (lf 860199)) (node (lf 8781650092566125297806) (lf 136347495497792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 127558314950748) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 114361558204472) (lf 1155085)) (node (lf 29140480991253) (lf 85766739034136) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 9298276037806919712880) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 945832893736435724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496403) (lf 107214061174830) (lf 114362497597510) (lf 15944596496403)) (node (lf 1531963) (lf 810733699665920028) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 111063492804644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1044949472692207636) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 1116999922454822970) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 9297978767246163886132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 107758515421244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408193) (lf 108857825738788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 114360618549290) (lf 1409392645)) (node (lf 15772115115) (lf 6641530507245635469328) (lf 15772115115) (lf 15772115115)) (node (lf 8855446076609906966672) (lf 927853678659469384) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986667575) (lf 801717702841630732) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 13086818328) (lf 107759387836476) (lf 112710479093893)) (node (lf 134702591025301) (lf 918833285130780696) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 122604942491660) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980590836) (lf 81370034765844) (lf 16980590836) (lf 16980590836))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 8560235117180634153034) (lf 1237015)) (node (lf 68723839311931) (lf 918820090991345692) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 7248535588) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 945847186716147748) (lf 3227925) (lf 3227925))) (node (node (lf 1826977) (lf 136352529055808) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 1008905279020531764) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 945863680263340100) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 1044950569250865188) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 9002902918560800620594) (lf 4765048839)) (node (lf 16174669969) (lf 837748699823554576) (lf 16174669969) (lf 16174669969)) (node (lf 1728661) (lf 1117015860944044104) (lf 1728661) (lf 1728661)) (node (lf 13872496543863466164280) (lf 828739301277106188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892722831) (lf 810737553593761820) (lf 127550328897596) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 123151745286168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1004410478975811604) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 9002812830075578630164) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1044950569250947154) (lf 1269787)) (node (lf 1564855) (lf 8043699236229295472668) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 1004418176765280294) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 909824986230177828) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 1008918479804039244) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 9298276004821570879540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419314385) (lf 1044957722384859206) (lf 141303419314385) (lf 141303419314385)) (node (lf 3293523) (lf 801731997163995174) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205143287027253252) (lf 878297594512916496) (lf 936856486981173304) (lf 9740205143287027253252)) (node (lf 100617462112403) (lf 7600977371862391160848) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 8043744299713359953998) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 936856484028383244) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 945870284111102020) (lf 3422724115)) (node (lf 4362543157) (lf 1117004865827602456) (lf 4362543157) (lf 4362543157)) (node (lf 876579) (lf 1099000914557960212) (lf 876579) (lf 876579)) (node (lf 8658034753) (lf 7305793440084505690132) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069845) (lf 1116999922186387510) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 819750793988456494) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 1044957721042681906) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277107) (lf 13959135268) (lf 3277107) (lf 3277107))) (node (node (lf 1368103) (lf 1135024764781297750) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 927843783054786618) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577880243) (lf 14966980700) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 882796790993616934) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1044926380263669798) (lf 1335431)) (node (lf 860217) (lf 819734300642705424) (lf 860217) (lf 860217)) (node (lf 132505178595533) (lf 1080976068271767616) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712114405) (lf 127556167499880) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887797105876965343236) (lf 1135014318145765392) (lf 945857084065988664) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 1080949679992307736) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868826) (lf 127558314950719) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 1044912086612508684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 918841538044854318) (lf 8560235114981610897478) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 8855247889082935050268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 13959421988) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 8560235087493820203028) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 112161125400640) (lf 86321998758028) (lf 86321998758028)) (node (lf 118211393151111) (lf 8264979113515059462196) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408012) (lf 14966030396) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522881) (lf 114362765885476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 7305739413381651562546) (lf 4630683653)) (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1080976068271767624) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 909804095509135372) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 112163272884248) (lf 114362765885500) (lf 1140973579)) (node (lf 134152566751380) (lf 100059853537304) (lf 134152566751380) (lf 134152566751380)) (node (lf 105181121531399715726917660) (lf 122604942622732) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007735) (lf 6567788569145960087572) (lf 1007735) (lf 1007735))) (node (node (lf 5838659591) (lf 107214463893556) (lf 1044946171472969802) (lf 5838659591)) (node (lf 35738221977629) (lf 1116978477548437532) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1004396186532397094) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 1098969576328445988) (lf 3375385) (lf 3375385))) (node (node (lf 1826971) (lf 113262784528456) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 8265060178308352278580) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 1044942872669577284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 7248511012) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355901063) (lf 13086515224) (lf 1098992670234017842) (lf 13355901063)) (node (lf 32439284441139) (lf 918813493921579024) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007237) (lf 1135043453861691464) (lf 2007237) (lf 2007237)) (node (lf 16712130793) (lf 828739303424589836) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 1099005860212703292) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 112155286896664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1004413777510744084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 936849887495389204) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 107214598045750) (lf 9003056058540317540434) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 8265069172313467502620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500738633) (lf 105014501408806) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326245) (lf 1098976173398310948) (lf 3326245) (lf 3326245))) (node (node (lf 15100813469) (lf 1135019269370642508) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 918834384642506806) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731804368) (lf 945866978798223434) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3490135) (lf 801731999311478822) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885804043) (lf 89619861864464) (lf 9002893914660080746552) (lf 2885804043)) (node (lf 8929061901273753084066) (lf 9298077826646756917264) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2040023) (lf 8265123242996786741326) (lf 2040023) (lf 2040023)) (node (lf 8255332443) (lf 9002893890470824935436) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570256915) (lf 1008895937198424092) (lf 1098992671441977412) (lf 5570256915)) (node (lf 8120639541) (lf 1135020364117164056) (lf 8120639541) (lf 8120639541)) (node (lf 1990885) (lf 122606955348004) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 8560172037099036901396) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 107214866481210) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 1116988373153087534) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 1004410481391730744) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 7248248868) (lf 3506487) (lf 3506487))) (node (node (lf 127005338427527) (lf 1117012567442522202) (lf 127005338427527) (lf 127005338427527)) (node (lf 114362968211596) (lf 8265060181606887161914) (lf 114362968211596) (lf 114362968211596)) (node (lf 2007157) (lf 14966980716) (lf 2007157) (lf 2007157)) (node (lf 3473761) (lf 1044926379994873894) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p28069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128e26884a2893f134424f449d89a21272250c4d1094145e61b9917889d3133c27440dd86e203728dcc357237146460229190a4df05543fe874190721d02103c553040d49b601f837ea4d7488c1bf52698a0e18aa3efc8030fbd1df641c877ca4cf08bc194526582c6065a931c60b06fe49863d5882ea4bf1cec41743ab8aa2152433a40dd80c2154c1d540d981ba0364016437f86ce0dfa92ec509004247da91ac4c70dfa137a5eecbdd060648d2548c30305d62a4292dc6890d652f7656982f117b949660e6833524af05640c5474b8f421d2a92ac1db2479494e345832a89c7131c27152518a9215d2927c5b70b6a145a926c7fd106f20e441b524b86120bcc1828abea4930c2418288b2a48f02bc0cf4e8d87ba0fac74652458d961b4c3574be186ce00fc091922306fd2b1e5f08ac6a48705840548196a4832ba40378a72a47f26dc18188cea47b131c37e84df23d20d82196c35506591dae3c9876a97c30c0c1788be0958f2b1c1758adaa47715442a686e684e307b413852398d160cb291bc57f03d6473a8efc70123bd48d656082eb15a5464e0f7854904091db62e691930ed93a760618246865f0d541974e8b86aa1a2c1974e7d82c6067273cc6eb0c061aaa73ac1eb00f608b240fcbd31792207c5eb4b95972a39d473c83dd1d3939d65ca8e7507b639f2743c3b30a3e0dfa73ac3e1172b3a2c74383e71ce90b9e1739235246e2e441838b94a46f0bb417a8bb0a46b0b9c55d8aaf05de2aca919c6ed0d55462e1b58585231648b2918c3e307be441a917c03b070148b60f5808304590e0629283808f571fdc3d5522b81f200f415791ad234a048a39dc7f70e7548a62ec85d30dcd489e184860aa44b0d9c1f4818123664764911c7ad0e7b1e4c39e52218a0a141c34b521f89fa13fc34b4e938aa63a4a20bc4cf084a035c20b481f8dda19ec2cb84ab0d5a172c4238849103d4876378835e89c3131c37c84e08d7302ec05780a90d720164016466f8a4600cc8e346618cc219bc373521b810608aa3b9c8410ee53f9e06b80f29e673f9c10c82131e653f9e7f3820f1ec5486690c852b0a4e443290ccf8d0a463e3a90bd21721fa14a48aa52178a46149487f521582221142162c351058947961a691e4840f07bc030824d040d484e1648e92a423022c1e8520f82ca05841e8520d869a1be48f391f324171e54904c8550ed906d60da81c501e5481e3fd874790921d1a902c6870d0a145a901c5870b7d47de0f78206a303022c1e94e9383de4602742ce8521fa47dc8764e859d0a0f7c1ee8e929d0b44c41f58e84a403083c7d851ff8a5e19a42b851fd835203aa8fdc6890d6947e60ad8494a3ef0f941ee8e76a3eb16b42e651f38b5a07e4123519989aa03848cc51f181160f52226c68d089a127a8f7d1ef21fa0fa474951ef87ce0fb473b51ed9d1e45341f590f8a3d7131c0ed91e509c247a63ce8801900620028f3c35105d647960ed8362a3c71a0c0ae831ca3c30d5434991df8b6a1b9a8eec4d106aa1a5437351db808e0e1a0d0c61b0d65067e0cf81af0341473e27c91cf0b41476614d80f70249210e18182f117bd1c7e421871ea3af1a2c37351d590261d628e9c69f07da16828e8c70f0f450de61b38378a39f20444208806a39b1a7c30651cb83ce00e40fa51c98afa16728e3c1e7238b0aac0fa51c386ce0e028e0c57f0b3946fe1be85a1237b1e9c409c833102546ee15591b78d4218323b1d1b70ec546e6324814b05b51ee63dc91b790821e8a8dac181014546ce294803f070146c62fd8695050546be07c8124a35b14ac15781f4a357073c0d684df0e9a21543fc51a986da178c07c8446a34f04948d2c75b0e73206c39c46658f722104390465d8cba199437351a3808a0e1a8d0c18107da02928cdc743100620f232fc689093d168e2b7865f0cda1b9a2cfc373233513b62d184ed0b3d467e0818134a33b15f41f085a0a337163c04983d2820b1a4c1954103820a040c0e351998b7a105a8b5c4d50b7a106a35cc193032a02a40e3810322d51ade35b86c90d7145ae0f780bd005a064c0ca916aa2fb07cc15a917ca32f135420b47b58fee1ed28c3d1870ec5465636385cd10a6464e42a881c8f5f21043dc470f8e1e1eba7a2c57f0afa3d128c6c8410ec51f562bf918c8e2f1c5c3ea480f8a760e5a388c711101d464629887748eef1c5c3bb47b18e221ec28c7c7bb10661f4a8c6c8110b41462e1e191898e361da28c3c84110211efe37685cc8eeb0dbc1fa83868e371c6c3df47658eea20cc3b251858ffe1cbe412872e828b05140a4802ca307051c0a1802ca3030184104517f8f0621544224361869a0d82174c2b1020e0a02173d17f05ce0c041748abe85cf45fc5f082e715b545fe17d82e305f22b1a8bec1070be60a028bdc1b1037206728bcc16102ca0f528bbc6cf0d9a0dc41b9841aa2eb45d484683eb20e945d61f283df20f945ce1f590aea2e306cc0dd819c9cdb39b473883e921b139b61f583e71cd945be8b8917322dd4106820917505120a747ac5175a08e0a2c7bb5173a2e63e04145904aa2e345c41508289053a3d7a8b9c28f054a3d428b7d16f22e345c414a82ab1e9d45c67b78291208945be7b0903b053241c28b6c2f905f6233a820d0411ece0a44834516b80ba071a1bdc36706f545a6018802f006638b28b3c1db06bd) (q (ReplayFast.packedGroup 6 0x49dc5dc5225894a4892940cbcf25024c960ea8abaa5034a045e752ef867a4bba940cbd3149a1be49439280a64705940ce5321833e4c7e23186b68ea31cbc3a847c58fca1f1298ec15f0256066a98dd2a306c54c6636586d30d694c5e2d093158e562062989c70325fd4c4637883372599190632086e6a61f0edc986c5b3080d17de2fb86e6848b16cc122530b8e361d4a984c03b01454c1e2c68238a60b39f419b8ba0a607129c912d22503394c0638191faa5ff1a2c35a52fd818616b439952fb82b20cd40c652bf86864afa94dc0c301d5293694d8a4ca5f31bbc26f52f78ffe208c3fc92090b5a47d410b8854a5eb0d0c96252f38daa0cba978c15925df19f418f52ed8e1213a2975c6f125d30d8435692e790361e5a95dc68925754b963ee8472a5c74a1c2e552e1816e04c40cc52df8e064a9a96ec75f0f594b6e904872ca5b31a0c1db8494a5af460c16e52d5819e1022962c1cd25894b4e34a84a2a5a3030c96652cf808602f2966c361253203aa965c5ad253e4a242e552c98b2e1bb425b815b0cf60edc35692ad09294b1e30b86aea58b12d491e52c382ba12528fed1fd03194b062a491f6a57f1bc41b052bd83be13a295dc16509414ae62d58406a56f154c1d452b5837603ca959cb2117624a7c3cd8823177215948fa825316e54ac60ad84af255f19ec24a52ad8f26213a955c5ab043a1732954c52724e247542d052a783c210ac27452a586c24a8e3ce92a19002138a94ad295080d173e0b78695094117262e786bd0b914a7e0e6929d8df60d8294dc06f15754a06210928117714a66398879ca52f1bf41b05295876a0ff2949c52f0ae94a4641185cca51f02cc1ff5207a40e137a946c68909414a2e2d5838b08114a263cf8828a50f49e427152858e861e72941c42f084a2f4c940cbc524ff159493ec5ab0b9949ee26f92799002209a93bc25904a62f4c5b992678aca47d2925c5b3048d492638b87a8a47f19ec2495231824a002c051522f89be1ab4915c81b0ff51dae3d587528eab1dac3aa522582ca2f2290ec7190ea5486e0d6880a8e6703ac2e58733105147e62dc8418a3df14a493151ed8b72177a419c67b106547ae37784b509bd479e09d91aaa3bf208c2e551d9822217f414151d38d56148c35646b980861ae28d5c4c7235546fe1b391bea34300dc8d051cd8a4647328ddc52b2375471e29191d2a35b0d348f5518ba3de47b28b3c35524cd3a761f292309d0f0fac9174ac7806a3a1a42dc68723bd2166041918a90af492491f485586a63a72429d24b158d21261a6921c908f079c915438186ce0e02420c03f244920e62c2921a906713248fc480f86d2203a416c03d2359209629591c690071bf48f347f7807e47623f4c6ff03410d8e1a68362848b0d4c122422983d608a2116c1eb045908ae0f5822a878f0dac1e3439386d20e4a1ccc36907310b1e1a882c6848f0d4c12343c386d60f0a121c353048507d60f381f484e707b4139426f83da09ba3d0c34d22cd0d7e1a6835e86bb0d341ae435b869a0d6a1bec36706f911161b68444872b0da41ca439786d20e5a1cdc369073511061b6844088870db4221449589921252203c4cd080d1d3e3d0874e8f3f1e843cf47898f421e223c0c7a10f011dc63d087708e671e8439941ad900606b23a4c8030e911f2e40187ca8f27200c3f4473190061cc23a1c8030e85003e3c9800e8f231e4c3c8475f8f261d7a395c7930e551c663fb87188fe71fdc3f947298fee1ca23ebc7f70fad208e41288228f9320943e44761904a1d823eec8390fb9206e42488468fcb21243f2478590921e12403c855100d1c7642a871c8fc721543f147db90aa1f6a3e1c8550f851e0e42a87828ef721543bd480d903620b23f8c81b0fe11e3e40d878e8fdf20cc3f747bb90661eea3c6c8330f191c96419872489f3210427c470d90821c323e7c8410f9d1b1e42d86c690172164363480990ae1b1a403c8530d8d1506406854089f3201c27c4755901613e23a9c80909f106b63a981ac8ea31d440d6474f8eaa06b23a6c74f03591c763a681ac801f1c7400747198e32003a38ac715001d1c4e389800e8e1b1c34007527588160ffa8e2c1e70a46471218ec34f06390c7e1a7831e89271324249446f899611ba238c4cb08e111ce26584728813133420443c186d60f021e2c36b07890efe1b583be888f0db422344df898e137a26dc4c709b5137626384dca46b076c91a525386aa494a32fc4d10cbd48e61aa9238a427154c909527383b213828f2c6fd23c948b62c2922ca41f0dcc907521186e6484290ac5fd242947c61b991f0a3670d9c8d952718a4e472a8d8c1f32361478e1a791e2a3030dcc8c051db86de476a8d1c36f23451136268844c8eeb01143ba410586aa0412128c35904a1106e26a841a870f0dbc1c3449b89a2126a1ebc37307ad0f461b983d0879f0dcc1e742e983e60ba220ac4d50829104e26a84128833135420c42d986ae0b6216ec35705b90b7e1ab82de86630d54198432b86aa0caa194c355065108260f78208840b07bc102420b83de082a13ec1f304f90a060f9828088a30dd4228420383de080a1d4c371075111ee269847a85af0d5c16b42db86ae0b6a142c1f3050909fe0f9827e850707cc141423983e208e21d3c371074d0e8e1b883a2874b0dc41d243d386e60f4a1eac37307a9) (ReplayFast.packedGroup 6 0x37541ab8359040a34a43db875f03ea0a446d14d298a0a14dc8c08bdb88020e5a132c07b013d09861aa835704ca09845ed480f9abe0d541ab8359043a080c1028d0b1a2234d4025801b0a0a14dc01a83b3047233f41358d1707a61004407870f0f4634a41bc426b8afe0d9c0f6835506ae0f74041837d0f4613e4386826d04d62f6a694c3e71a514ebe1aa8359275b163c0498238a73f2e3c9cf835906ae13ec10253ab9ab22e3a9d4c011070d4e9e2c283c2a54314141e9477fa6b64a843bf539f971e4e7c1c353a58e2e1eca8d6c6fd094a46b29d1c4cd019e06b29d0ca1f05de288a9cfc35706b20044101538f88a6127a6afc35706b2154c030820a9ab30d5c1ac91929a931a643064d418a4e07d48ea919c998b14c48ed4b8f9a8233145c784611a9133e600d80bc971f35645c783e71abd2e3e67c80410a5a2e3c1438d65a3864e3c3d643938a760e4a6a9c0830b0a0f126a3c07d014535066ac8cf903ce354c6b2882d19f2350401e8b8f050e351c3ae4d5399f200f45c7828708be35242968d529a8f1cec6a34d5383ea1d7439d8d411a8f351c09246078eb620343034d478306351a6a0c0f901ee354c6a0835506ae4e7608885fd05094e6e29891a2a733204c2cd47258e4a027a9cbc003000a08b43b28272a44f179407b939704e21de43b9873b1056489c091539785e20bcc091925f0c152e8e19a8ba2a72b01ec0514e758afe39d2392c7250eb12c4e58a8b13066e2c8a1ccc3b10a7601441cc535f80824d7a9c9c54707514c962f6810108893516406860a972f20343ad4b8f99f24c946a28d4706ae2e441aa8b8f0db21b4419b86b5172d4e369c6830ea723048c39c875b03e94e3e3af81f49a8b0d5c186938f1a8a0bac1788ab2a71b1b441ab86df061a19d2992d3251a820d5c14582991a8a4e346b2538fa64a350467c82911a8d4e36335830ea64b0d541ab827f264a17cc6628d65055e33e28fcc42723f14e2e1a08848a7130d3c33e8806a70f06cc0dd9338a70b4e145d2833717354e1619d834117d54e0e37d92cd83ae4b322fbc5fb0bed4e0633e86aca6ff14cc8d1537d8e12078421784e8a61b033c986537b816207740ce537982761bd49bbc1d526eb05543a087fd09c54dce0b78695093d48ae377922aa5334a641b1537182b24dbe33e831ca6db191c16f536b894a0edc896536983b24cc29b3c1d909c54d9631b8141058d4d8e25a818ca6c304ec3188470a6bf14b41bf535da30600b413b82daa6b70bd409c8633058d49f62b1927ca6b3052c23d5357894e2a8a9aac6310ca94d4e5ca8e9d21de0fac89e5351896212cc2528b64a69f4d3c25884b515314d3e57c84b315454d360998196a697074c1a086f105f20d7a9a4c35502c6071a99dc163065d4b86970933b00594d1e2de80e108314bbe0a092eea68b0c7c3c2c7850f2d4a5e0ed9296a507058c91c457983961bb404c92828aef15dc27d8578a3fb072c398874923f94d0e8c280ea8e671be40ec87328ea31d440755341823607240c551eb839e47aa99fc67b0d59477e8ef818a8f931f243ff533d817639f212ec1f704ba0b7a99dc15f0256066299cc0bb032d4c8e0a09322a64b041c13e522b89be48ac355532389960d3c31b825f058a1e04363530b88a2119a917c6ef245d4c161ba837309394c0e0b1819aa5df18dc16252e5803a04d2912c3c924491f1e97287c6a5671d3c3e6528f82d2071a912c6c90d9a12840dd9196a3bf1d243c34bd78ffe1b048ef4bcf809e2f3a5e9c21f0b992f3e29e921c97931024203853b26160f125e2c09f17831cac3d64bb98e321da25d8c7110f492e8636c86b496e7129c91a42378d2608dc1974b21a456137a55dc741149b1e641b14955a002083c7bf481fa412090a0b0ca4d12aa07745e280af04a609645d88b7317a6058493b8bcf03b62e84912924717824a3c23286b682c3293412c8bd304a62dcc2d68bb112aa02bc0ee8bd702c22f049919305103d05865908bcf149a09645e98bb112aa02bc55d81609643293412c8bd304a62dcc5d88955015e07740ed9303174125565908a4d176209645e9825316e62ee45e08bc9179e25545e28a4d03c2431e38184e8979307342598ba097732c84526895525be2f3c0e78bc50166094c12c8bb116e62f4c9928ba1030a060c1ff86b708ca38c25d0c6fd09be1ffc41191f50aca2ee24aacbd7164225541a18bb092ab293412c8bb117a61bc495949538fba1ff24a8c21d104617224a7c4df230a4a6a2d4c1df25d905860ef86f1178a25544a88953129e067c0ce8e7d02ae05940af816117422f2419b867d06c239ac3ca87970f361e0c40d882323c60c7c09892ef08c2115c03d802d0d52172c85890c7009614a42f285a70b5200ec99bc10124394cd61b0818d26671d243ce5331818a03aa997c7030d694cb60d784e8a6571c0435a53278b82096a992cbc51cd648f40c086b707fe119477652efa1921a7c1ff8465219d4af696e837e8e6716ac0628732a507165c97e52778e064af25e2ca4d04b24bbc5e98bb10df6293493b8425178a16ac5dc825316e6033c941881d105248243cf824704260d8a977cbb11577074c55d528182b24bba93bcbcf264a4a045e08bd3179e1be4526932716420774077922509be1ffc411927714994ca60af816100594c9e37c8a4d0966137c3ff882324ef))) (q (q (ReplayFast.packedGroup 6 0x4f7c3064da58a52470c3d187cf0bc6111c07c933908821ea46d293df0fe2203429484b926f218129fbc64b09094fd62be83e109120efa9f9cbbf163212a45de4da5854236929f8c45719e14fbe2868450a6234c443d653ed812e08f29f5c4d109aa11b6049858f07ad11ae2f98282880700dc07c836d24463a1a066c46d08d61014201921a81930324066870ca6734fac9f093ed099e2c2470b84d1160a129457c8a9b036e06fc99c53eb88c64faa9f6ce171b4a1a9471153eb9c2e4f8471484cf09a22a6c0db81bf1b4a06743518b051612129405d8af8a7d3134c26893caa7cf134c26884d507460e94282801b07ad4f9630d8314a7c70fa48e153e18dae1b3c35a525fa4be18329efc6a31b492a6e54d93df160612d458253df895212bc58453dd8266066a122c0cf048931a626984d118ca129c63453db8dae1b3c9ecc6270d654f5e0e793d5a4f2137a699c0411a65488e911811ea7a7134426a921119760fac71153d18dfa4c6e0ed931aa5234a441b15279a4f217329e7c6fb06b94a46948879aa79b4b9c3554109821211429e5c37524294f263cc87dd106e11cc1d88658a78f1a540b7832ea78b0d0c19e8acaa5d31bc433d92e8a78715f45fdc52517f54f0621485a8a6af17ac33e8272a56f018495b4a9b95364d5c54e51d78e02475a95ac1af256919862b985750b7219829dfc24923ed0d6603e83e306b14ef627a84468e731ce439353bb8f9e1cd23bcc7d70ef14e969d28440a7731a2424d53b7855205fc8d381f4a76b163c1ea53b380fa0f9404f533780fa15f499b53af8a760ec40288396a7570ab45c7817f105e1cec8d753a3859208229cbc425074d4cde1f283c2a66b0b2414053118e7a048a906c3eb06f946de32493589c4b13f427d840b074e387e00d83d28f1b07d41a4878d0eb1379e11a816b06511dde080829104e6379c0fa4767807a0c6407b822d0ece46343bb875704e613bc0fa4e13a492470a703c52d008207d26fccd5f0ca9379e3b987569bab073499a4dbd820217b42234d8ba746202a6bac3dd0afa16826b5c00b04e5357e3cf883e9a6b203440a4d1d83a60d8a688c6f70caa20fc3cf83629a171bdc1b14d0187ce0e02029c1e900fe014c0074cfd8912111a676c0c303ae4c4265cc0ef0179328e00a802301792fee8e191bd0b392fe6339835706252f662658444971f178c8db4b7b841e0712130c81304c11ede2bf91c686b312241e2426da3aa1672130c3c5014612bc8ce41c5838a08749d58e1f27561edc5c78bd91b7a2dec3d3881304da09841ec83590b3a17045fbc0b304b52f669d587b704c20fd46fc4b8f838a4eac2938e1e8f6f4eac3db8e1e96f70714019826107b22e3a3dbd3ab19720714019826107b2149c13687b71bce01f45bd87570eba1d643d7872910260f1405185a1095e384a5c7d3b306f92dee9d5826d038a149c5c78d5f1baa0144019836903ce0d5c1ac9271040a368c29b8d7505320a5c7128ced08ba381c2f693368f6f4eac65c93af1ad64eac0e280330a4e09841ec826d0eda0d5c10c8d8b24e20a1c186476d80f61d5c3ae8759231a1ca4409822b013e16742d085ad0dda1db442a426d8afe15f46b593af1bcd071613681c5005e328a3d2c319272d09b60e28261006a2fe468541c586aa0d645c78357040a1414101801b04721e9467e826100964eac6978d5f1a22342c1d88bf9194601ec6d18d0103da0da429b83d90dc6071469a851b0afe2fdc1f7841b04da170421684290b3a2f645bd426d83da0d6412d93b508561c8413687b697f30fd468e4bf78dc61b441ac81b50bbe096a5ecc26d10212dee1aa835706b229645f58bd916f62fe45fb85b310aa482c401426d8e1a09b427c47b786aa0d5c1ac8beb17b22dec5fc8bfb17ee033c90647a5a75634bc1aa8359171e0d5c10285050406006c11c85370a3e09841ec83b306fa1e9438887ad0e5633f49da85c10ad2192c3db53b587b20d6412d80e50166099465153b3a7562e3c6af83b3075e37529d8c6a51a8109865c78d5904c14e7e333856e8ec71d8c1be4261a73e09849d885210a3e342a9d8cdbd0a5a34ba9c6c1830249466e160919b057509865c7939f04c1466e1aa8357020e0a1268bc13b26aa2f6e8cd81548f6f0d5c42983131a091ed6311867484d71434315426184c209ac14393b10f6a34bc14c8d748f6b0a1c9d885ff06ae0874680828f271a3412135c26b1b7a0874685426b84c2357c9d987b704d60874688426b8f6e09ac10e8d3484d71edc1d6853b0bca07b41b3835506ae0d6410e8051006a080c102801b0a0a08e467e857f04d61d4c68b87b517b60f4a3dbcd5f1baa34bc70f83af0f6e32e41f5927125ba0de29d9d3b31b4635d29d9d3b31b470d541ab8359276e080a130c35506ae0d641308da327664ed49dbc01d050a141c10253b586ae0d6410153b3843a34029d8c35506ae0d64105c27f04fa141c00e820a9b470d541ab8dbd1a5e38946ba80410be609fc14282b5050e0acc07a8ced1b1607d43ae873b101f054c09142619abe0d541ab835903da203c6de8dd51a5e387c1b383af0f6e32e41f583790f461eb43af927104c2080c102801b0a0a14dc11c84f90afe35aa3dbcd5f1baa0ebc028804106ae0d643db8de7040a0d541ac85050a6e09ac6b58d29811208e23dbcd5f1baa0ebc02880411abe) (ReplayFast.packedGroup 6 0x133c2688c51169212d46294789875a49b2340c4a715f117a607c8cfc8af70acc14043c58be618aa040c7e1010105ee69681831a11020610f821d1a0d00362ab800d0b0201546548cfb08ae355c29081e701fa0da407f80811ace178c2308d4d075a20241bf87a309f215ec6b140818aae1a04006cd5b01fa00346a683ad1012147c1bf87ad0e5632746ab84d109aa02040bd8d4f07a2484403c8d6319520fb48da417b89a212241ed8c3a810303f40068d4d075a202428f837f0f4e204c3d6873d0f461f3c3d78c9d1aae326464d84c507b22d4c6a784890886111c27a85e9078a0efc0408d630f12047c0bd80cd0b8a1a742cc4b53993a355c0068d4d101203f41d6851f06fe1e8c3d787cf0f5a1cac6618b531aa1330e1ec8c99195206046648cc31a9d332624493bd06b1330e9f593951a7d003664e8d57022a03fc0db81bf08be359c6ad851d0bc635443a68ca90332060466183ef1a9e358c2be800c9987356c6b386d70d9e358c35783ed0d3e2d6a64ec0fd08a6353428f8809075a114c6a684d309a20dd490a8d43099e11546b3829b0bca4fdc9314c9989a6134407c80f71aae4f2c6a14809808233ea07ec21d01f91936156880881fb134c26a80fc8af715ec2be864d1a9d1c6e8d2871a989700f49db4b5d85920a0400e93a281ff087407f480983061a8c38a47e18cd634ca38dc03d024503fe26984d501fd1a0623185808c9f0b2413f464d89a2135404583d68b03330c29ec21d00a513de077843689b338ac70e86a51b5511c617c8155250a0d7a237c69f0c0910161b387b7237a3a1a1cbc02302690e3e164820284c30fbc671405580aa4fac9f641ed820e04d2051c0a3238505f63d79336827b0ecc1bc40ff8a7a14ec07eccfb01ba3452073c1db0dfa0d8c8f4923480ab014c26984d504c2039c6758cdf01fe015466d80dd042e332202accf719d6335c28e803b27c61e8c3d783e300fa025c0db81bf033201541e285830b0213dc27a83c106d6134c26883ad080a04f4625851d00764f8c3d1838f01fa1c3209ec43d08cd03f609e851d00764f8c3d487f1101a326426984c509a2339c1ba9215199a03f40be86310d0105f623887e10fba1d3c404817d09b212ea02acc9d0a3a00ec9f187a9101a1e8c387836b1932134c26284d10912122c6738375242a33340f685e50e36193432784f90b020ef440587df16ba11bc23883ad00aa0e5a5aec4cf09a6135463c84a916b9327626984d50a7a14ec66480dd19b51c6e2f286818c0a16be3518cd281ff33dc029851d08a6339c2f185af19b614ec07f45af89a613541d1853701ff00342be8cf481cf11846bb826100a6115c6d283670a3e00ec1f480e701fe37846f785e323861e8c2d784f903ce346a2d7c4d309aa14f429d8d4f01ba372207fc0530a3e115c07f821d1a4903fe1f4803b06b21ee48e140e788ae039c6f0857d1c1d039e27a8d7704c236941f4803b00a6147c26291c30f461eb43e7872b0e3632746f783b30d02111c00580fb01fe37042d78dd71bd2039c04f4de9a566101a6ebc3e9007605f4074809c9b83134426a8c468d030fa401d851f23861e8c38784d309aa1a049d78dc901ba085c6a74681876632741f484c50d02025c26783fd18791a062d7868107d200ec28f91c30f52203427a84a70c0a1934327880710161fe46e081a709c537063e584068e370984029871b043a34f23a9c3011a2d1c6e6bb8da507d200ec029851f2386122403e87a9101a1eb439584cf09a613441d98c5127ee13d430284b515c601bc04e400d89120dac1ac87bd0e361c5c3a9800d088d3696029821d1a1d042626984d10211363e08382829aef014c10e8d2c9a67133c269848499e3356c06e8dd284c3118c6758cdf04c233d265dc4891b79098603e83e300a6146c2be8cbb19ce116466b803b23861e8c3d687a70f5e1cac1304cbb8afa0dac1ac87af0f463a1c22f8cd6856b17cc08382b50505327e164917c81471eb439580a296ab4e545e0838080a7014c2318cf12672133c26984850cd6054c6c74b5389a213541f892108f131e9c40987a90fe21e2425d84b903921a74066478983aa1e2406648f98ca220dc40447898df21bbc2cc47158bc6497c8d740538e2a370402983d927a637a41ed8e168e2b014c6fd87150e9a32ea38ace2307da385a029c0531b821c546fd874d87ea133c26a80ef08651c560298dc10e2a37a470b8cbb036e06fc2308cf1033206046fd84d309aa0fbc5a98b5527ce2d0c1c58dd68e2b32ec01780531b8238a499c81b7037e13441b5807d1c2e114c2308e0b19e206642f1848901f2060447c8b49088e01ac38b871480a734cc0294177a49a1962029c053099e134c9fb40539c52014c2f1852923861ea4406860527be385a029c1771c5214a48e187a9101a1e8c3b987ad2672327c26984c509a2382c1ba92151aee4fc42f2873d0a520d9c14d87f701ee183430581c902b64d5c1398271095e124c19e81390fce1fac3be87890e9e4d6c02992f082ef38a429491c30f5220343d6873d0f461dcc1b39339193e134c2688da51c160dd490a8d7703da179470b845719e20a6c3fb80f70c1607240bb82710e9a12d4306474d899e134c26284d109aa321c63f814126c203243ee874c9b4b369470b526f82760754377926f09bd369671485292386178c3d4880d1b4a)) (q (ReplayFast.packedGroup 6 0x25de4db82ed12ed519e19c8bea8f8f12d43e3423584ea379a04ac235012951968538e6107d641eaa31c6fb06bd5136047944ca8c3165ca00545f8dee0d7aa2ecb3b17de0cf4617545b866e2caaa2cd05f05223ecaa2bcf77208e0a6486753d98daa1b349ec5455a82e2c2aa29c337165148be2cb922e9ebb3aec14d8f5ca8a317cc140441581ae1052616c6f50dee30b276ac2991da94e8e37b93a2a89f076c0e781d5152951362c48238a897152c1d14bd589f62f52a24d13f07b644225f8cc33167a0cf45f84c2b968212a4615493d927a45b40b08307115124f649e89b7060222ca599c333067e0d04599544795ae072459d54458daa1b3435a4c5b8dee1bec62d4bd589fa16fa58fcbd506862c7aa21c4b7095e31aa5bac62519c52c3e587834316e951062b0943fa2420ebc882543d810e02140e341ab8c620e2c0d58472a5df097c9774849860e2122a1dc13705bd11360b7844c977b12c42538bbca87312a40ad91aaa86f12d49039262a86b22cc17a895ea8630e2ca1884e2a867150c2b954318f924b529e4c1cd067e0d7a424c13b0c62074c37b8343279221225edc1390c662f6aa17c2f902c150b616d82d9028e47daa15c3072696180c6fc4b218dd62c82a14c11503112c860e78b20a84f010c09a542584ea0cb2a11c1ef03e60b62590c345096a180c59084dea3bf446419e815923bd39c68628e71216d196e32d940ea3e715847ccc2ef1f091aee7cc83af1f15196e31887db106a196232bc65b0d76195a888d11107664382590c7fd0ff620dc40d86550d7e39e23e2d1f30c6f1f148fc4141819e050431b47c796424e0231bc38b0c6e1f1aa0ed41d090950861a08f88a83f114c23d541d889246da5edcbdb0ca946e637a84e29f3b09d48dc4f5b82960b7a6bbcd67076235da6b3cd671f3a3d6c7e24dab9b563ecc759829b1eb13d6e14d82af1eb5506e13a82be8f8f1f1c204541983ba355aa0bc4b506864a8aa0ac11508cd503e09d940ea82706e416f42c582720b12a08c6f50efd503e1c5863108e51dfe0ea877ea81b1be42714f9d9ace3ae26bbcd771f3950062b09400835706ac2044f8387660ec47c1540b9f0e50261d98faea80f01048e154058dc61b8436d82df06430c840e354038c660bd432c54018df2171c27153ff8c5214d29fec10d038d45d68ba8e631cb20f7472d53fb8d4a1a8485253f9889212129fbc53f07354fc61ee8380a7cf11842298f2101f2455a94dc3f125354e660a582dca24f44241d79126a2374e643ac5081a1fa0ebc88d5031a0ee0ebc840477ba0560ebc81842c78ef60b1a9f1d13f1d3e0f7c884529590021f2c27181a725294f7e0e693d3868621223f2c7e50f2d4d6e339935a832319cc2bb418f831e068c0c853c3855e33aa5d8cbb106f13e767ce8eaf05363d529dfcf8d1c920f7c7d353bd8dea05da052c0a51f4e3e341ed8fbea76f01848fb53ab8cd60c529d1d39506bd4c3e9878f86a72b357c32c537983aa18cc09c86f509c61ff43a0877d106e0b140aa829b0ca94dc637586030ca94d8e319813924354d6e3358534a6b31bd40ea84e29ecb3d947b14ea59d4a0a6c7965357a37a0e0299cc3af1f394c3e1d78f929ecb0ebc7b252fb88a646da978c1db02ed4b661c584729f13076c7c452d1820e0a02874c3b1076643a2951d23523d21e827c4c6fd25461e820bbc17709c53e163198658814b02947c483e11f0902961ee83e71f45028605280030141493692684e28b8f1ffc41185c69cd339a41ee8e66a5974b2c7c283e51c794b2e1f583dd1c7d4afe7c383eb1c8139c61ef8e70a21b44348a183df1d454ace0ee8196a53710348c0480981ee202235cc1ef0d711dde2f687768ecf0a4c3b35227854e489a8dfc525237d35966b290fa88df148c2374b8f855a2e3a947c52327554a161ee93c2a4c7073c9b1525f8df64b2a91ec1d725a123160e788c4995312a465447898a3e1e228ebc35523ad485601d93e29aeb14946ba51f9819e4c3a8f9c15d25b146d60eb929aa34b076491e517d86a647ca860c52d218135363248d4ca2330cf49b850e3839a4afa743c3671d0d2b1e1b38ac6907307ac41c482d83ce20b23d0c6fd0f41128620e84a09abb035c8fc400d801a3572860c04106f942be85790c113320cd448450c1866e0d0c46f50af92fa26e419e88e2827b147c09e4ceb8a5a33aa82bc07b0afe08aa783c52f0cce4942766c5430a8a1b9a714c549277d0b1631982c49c4708bc9e34e1789be1f242044e0b82ca127a6fdc5090a0215ba6f7c05f074937860dc81b10331016e02d81c69baf077406981c69b9337246b283b121f537266b290e29b830c2c102476d8afe1db26d5cdab052e0abc82f4dab9e360a647674d779aee0a6414b8f069aef3b3415790569acf359c83082af1da5359e14c82971e4d35961d983af2231358e2fb82829aaf135406b81c69aa3074c0aa4d4f83de0dc42a992049a9b11549ac48c58952137a461c8c3118a145a6a1c1cd03ae074c50c4d3f8fde1f4a68acd1507ce0f748604d15a1660f848574cfd86660cd458e44a18792489427481af0366128436a919699f703142d5840899d701046b24ce38d9a1b543574cd389a24a3a654c15b1951330e0e7818a9953073c0c64c9d839a4bea64dc6f526a93266402879f23c92d4e01e82af0e2920262f282708fc3) (ReplayFast.packedGroup 6 0x5a60b68168a5cf1aac973945eaa5b54b420c553182de1a54196416982d200b25c4c25317113f9e0ee8fe6a9cb539428b552f8e8e1e5c871552d838211ea251c1bb09454b4e0b792d28d1b1a343488516aa5714ac35182ab293d54a62949214aa4f035c20c552584924a6aa8ec253253535b66f5951d1ad9548e10e8d2aaa43114c65947d78fae20baa8fc0391049547626684c9010616141e354ff877e53fca84551b88c233a2a8cc7050bbd545e3d7951590224672a89c66f1b2d544622b8cf284df179414c826e9adb08ec6b653bba77646baa87c5e30992132c2204d3f8992132c2f195091a7e1102a84c4c9098e5422a86d5032a171f643af882caa131a7c25c43bf899a13242be83be872713342658392a4934924a8155078302540c69f84baaa0b060425d55038992132c07c8442aa030f04a7fc7af0fd909c62f6827092a750344a98472a9fb1a84291859a8eab07ac3aa54fb86ae18fc37353b581264ed2a7ac06129e953e62b6856b0a2d40a638485b909d206cc20c4f83a0520ec481646bb9f061aeaa7bcab500de2922a7ac553074d53ce03a8073143953c628284fd0ae93c3e2fb827e9e0301bc54b45f99e463c041ed8f0e8beb17e42fa86e6a2ff1bac33e928122fe1aaa2f8cadf00de299a2f7c5f10bde1b9aa3bc1d70dee51dc1b1524b819e492a661c34319854c6e37d931aa9df18ec31c8516a9db2aec0aa45cb8b56172a332d3b30cca4cda943d28723e953ae37c9366a9d31bfc35754e78d8a173271bc30723c938b6716829b1c6d4c5627693150141539601283d4a6470d0c6ea42e385c64c8a5aac3eb16a9538e1d1944b29c3153c37354d9a70a5362531ca632111537e0f78250a9bb075c1b054d998320ccc5fe54938de6524a410c5ab0de615842e68821104e1f74a6c5299a53203aaa6dc1d7290d53663e581aaa9af158432c54d580e6293a9cad39506c5534e30d86b6a92b1bcca4a54d18c4e1adaa67c61d0d6d533637b931aa997045492c476f8ada15ac9024127848a4c343e5876e810302040294121824e0014090545d8a8e15ca9ebc6f927ad4e7e2a1939e96d70cdc5b54c05980a5172a64c6f90dde30caa63cc5918260d0c5a554a78aca17225a9c52b16a52e3e2918b8ea51f00dc94754738a5a529aa34c6f528d14ede0e89472985b1bcc61642c585ea0b1296ac5b325a94e663249398a537154c9db4de98b0e4a6a066c4cd01992fa62668de88cc313543304bdf97d22f7c6104be985d60c145f44bdf85e62f7a93cd2792819530ea6394c31841531e182830915a9397684b8e5d07d641daa62c1e109d1530e1818af6a983150c2988572a97f12e4a5ec7ef0f4d52ee0c0812500160272a5cc03f00823acaa5bcf87200a084487d5115a28e0ec488a54b583c210947f354ada95a08741079018a86b50d4a47454d8a9a0812a54cfe5041e3d823aac5850eaa20e293dc6f924f6172aa47d48f28d5171e37c85c709bd480603a8ad89fe70acc16f4f3d9fe63cf47b64ff39e7a083c7f94f3d8432084c79e5013a402404a80fd4a9203e083c7e154a9843a52a2a59d48f253944a61d983af225152c62b086f30cb5523e944948ea74f020c9d34e519c8e083c7284ff58432083c7fa54af84263cfa71ace47042e38d2a56cfbd042e3ce295ece070a5a010495e54ab83f60c4a79dcf3b062552a679e82171f854b7670392dd21813fc61608f3b85920afa797cf2f043e084c10c8f3a9e5f3fc479782171ed53fc610e820f1fe1529e292851f1f85529629085270a5a4422a51c54d23ed52862f2860ca93f178c3064fff9ffe3df4a4ec2171e613ffe107821d1ffd525e19a9496a7ab1be49ea549ba936084c10c8f34a9373fac1078f669fa741dc1d9909498e7159c2b28c729e9b3d34795c217043a3caa7a6cf4d041e3f4a808d011042e087479a50119f5e083c8084be18a4a2f8298bc57f00f64c5c04f54998a4a4862a23d0dd043a3dfa879d0f3288d49e637c92788f931f24986549782b23752a0fd41f09094b8e37c81d525c5511ea279446a90f1bdca438362a92b50342b09278a92715842e6543583b6074c5724977a86a25da661c15b0952330aa48c52b03022d4aa35c6fb06c550d6a3583072869523e37d85ca9d070ebc741548d82660b02a45c6f925c551360ed92a58dfa4a929a9d289253949360d881c101e543cea2781d3039a2a72602cc05066e0d0c5964c05980a0cd45b44c0981660fe24bbc977119d2cc6604833706862cc2604cb6d066a30226fccdf927913a7637a924d19352996a3f8a648dc71b8c37085890472513404681c6972b2e549a98e9d07da0fa4879548986762fb2a43cd5f0cad52165328345148d520e099819ea903132c318921aa8ff28e451d833d14ad51f62cb9380a8f70ce419d8b40a8d31bdca344a39866e0d0c51c54798c061bac0eb82fb271651de6af9354a8eb0aa478d547383a6072451d4b39894e2ce281dced920760a5c7b053f783b6138a9d0c81b0d4d298e1d7907e94ab29549d08a630602288a9d0c2f905f628ca52ac161148e0c1c50e405780ae4fda528ca5527420c1c17a8a5094ab298c51982ed14a951c60ec93bca5e31bdc978546fa8de0d041a18a36a8df290c19f8a4e873f0e7c031546d802e009405e4cf9802233e2963c6d50d9a4b1aa35d43505de22b2a34c6eb185d)))) (q (q (q (ReplayFast.packedGroup 6 0x26dc37595632afa245c1a9857925921324363874f908a1d3caa791e7134d553e1b88375236e257c09c88b2aa830dcc1ba867d2a9d50e62bc92c90b8e26dc37595632afa245c1a9837306ea131c0e784b509be1fe4400880b2712553a964d57d122e0dc41b985a50b5a16cc4d995411349171e2bc8845090626bc37785c7135611fc4d3957d122e0d4ca1c91e7827622ca422d57d122e0dc41b980c3019e22044d28637884210522e3c47f134e120c4d784b50dde55f448b835306e20dcc1ba92d312fe126c98281590daa06ec20d89a5019e479c459457986e215e431b88450b8e35744d94845935e073c37789a1096e55f448b837306ea269426f87f90ff61f0c3a3881b23f24c344d592d312fe2c9c1f293808c6f26840b9802706de00641b9928a8b8f15e44d781cf134212dcabe891706de0dc42d685970b8e267489183ad220d15e64d0957d122e0dc41b98375108a0cf44bf92d30c6e269420989b30af2213c44046379356268425b957d122e0edc31b8832908b26840b9802706de00641b9884513664b24742825901794b264d08173004e0dbc00c8373085e4a2e05e8b9488270dc41b985b90846104a422d57d122e0dc41b98579110221144d2884f884a1052422d57d122e16b437684b706e60dd426680cf259226ac969897f1f0a213c42287cb2712558c4db899d251612044d34a03aad2280c48550ef86de0dc41b990ef221e0ebc4ce557d84a65542abdc36f06e602c41fe557986de0dcc1fe8b9513413b2e7658ed6a4e7231c96988ae9ca30dcc1ba898325a6270a71ace35043a39428c2d18524e555de1b88375027204ecabac9712ae746dc4f85571aae2282437c8a0eaae31bcc37a8a06aadf407ca5686a51ffd55b68b88250a25b0f748964a0394062832ab5c8dd236e23da501c4a91405522e2d5948aaad355a425784b513f955a648084a711f9559e1b883732a8a26ac4ce83b70956443c1c5847d134d559604c8b26aac70dc41ba86330c62257c8db89a6aac30dbc1b89123075e441aaafc13308cd5576aa289aaaab709d415d55598852555e1b7837307ed5556a4a89b6a7030cf49c05553a77226aaaa8c88100e626729dcc37306ea4ee2aa6c5bd2a99553e4bf867b25a626aaaa6c37106e6038420d554b837206c40cd54ed822a53b2aa4c0bb07f9551e2dc8412aa8b05949825543a20a439e1d890e6aa83107c20952dba6d24b6c122516b81c245aaa52c27516a9197e23591d9021a197a1d5c63f05b20eaca1653bf82be04a40cd527b8b2e49ea965d2cb277d2e8e1a18b1296672c4c5998ba2a8e742647d9829d219d3e267c482ab1dad3e267c48ebd052a3a9a7c4c293055a3d7a17dc2fb1f113e3613a831482ef18cc0bb409582d602527c5c3372701389604883d6980f0fbc7124bf1861a11ac16f432185a60c825b5c2b706292cbe5f88b6b165e0d0c6034b6b866a2daa135c4fd04d51866a5294731f1a146c7c546118c22186428b553f95ba0cec5654bf5868a2fd26cfcd9f1d21539e03e809ea9bf00fc1be4d6b863235ac116442781ae16e42139196a9af08647bb52878aca1be494351b983b246e2935d26b02413d6e3248f5aa74b4e941cc443388660964218547d881653d2a17c50709fe15ba950c5db0aed3896712840b070e004400992a1074d412e3ec84449d970a6415582af1d953b5e76b82970552412a76bcef505223b5a9fec63129ad2c9e0ac833d03192c4e5898b3328f62c9a320c4d30c814fae12591f6a7071bcc3cc879b106e208ca73865886a30d4409c874ea68b06e4196529f8de2056c2578dd4a3bf03149c151c1866a4a7c0ac9344a37f084c10b86589f0b1bb4a3e4e1d8a0a1434141942c9c370bf418481609bef26844cf802c917f22fc45d802c9bcb3794a178af69bcb0bec1838ab69577074c55d4dd3927e05844a1940f128936ee1b78b9484e304041384d9fa1f60fac8a84d8983e208f26b4c3eb1f61356e28284fd0ae134b628585030ae133c627d83a8996f07c4a6f4bc586ae050c9fe8b558c7e0b6a3b6c33d17d91ce61aa8357056209f229ec66725250b1e0e981d7145d05062d9814082ef1bd42b382f303f23e140bb8835034a0b1a27bc57f0b41098e39c8122809f013c69640e989a613540b6404f809e03a46dd874d1bed03a6027852d2a7e03a42e0826306f21e9c4098e1b238208ec6b4426389a213541ec92111bca0f7470d40e9809e133c26a80e907b213dc6fb40e9aa7e14b41bc87ad0a7a083c10c875f1ab63624703854923fe367c70e404f996e550c70e8cf11bca14f40278dbb01d20fbc6fb40e98a62134426a83d101bb004c1c3404fa7d635a403d852b007254fc02780dd07d6386a06ecbc506f1013ea9f84d509a6083c6ad80dd1ba60da410e80390a7a4fac6b4807b0a56013c0f384cf01ca03a46fb85db086e0f641bc8e1b0f4615fc3b691bf231a1c34116882d1c0e2d5413191de99e3550c70e852b196e14f41078d5b0a9233c46dd953f07be0de43d6875f1c0e367e1558d9e99e314c4aa08572809f134c26a804f00a233c2aa1c53d041e08646ad8d890a9247fcaa0c5db1bed54fe26984d507660ebc029816d1ba554f61f98045017954ee94d80e129e954e625a81cf245547a6a7591e928d554de0b2953583be066a309c61f0c26145aa99c1dd015e06720b6c5470745) (ReplayFast.packedGroup 6 0x21860e7837110c22304aa68d5d114e22dc46585ad28c1218625a86ef039e137c3fd881b0e8e1fe43f187c306e60dd443088c725a622bc19e8b2727023e141f288cb261a095c45348dd819a0dbc1ba88dd2abe228a46ec0cd06de0dd446e955f120d237646e87410ffa4d6246ec0cd06de0dc41ba88dd236e0c24aaf81d506de0dd447b813b282a055246ec30903aa0dbc1ba8467022a04cc0aa813911b91a9e46881a1142e0754066836f06ea119c08a93590ffa1d04184815483430dc41ba813b02720682066c0cd142e23442ff88f3107a0c2435348f390024d62353c6f506e20dd432a8c9b0c660682066c5ff0dde0334353957d11e623f445188d5060e195441e880127ed23f61b983750686505c25a88e1060e19dc33d849b118d23ce1b98375120e0d0c25a88e10cee19ec24d89fe8d4f033437785ff09ae0dcc1ba86a70936280c0bb944f246a1ff43fd8805106e206c3cf88f3120e27fc1a186aa91e723cc45188d5060e1952479c34327a61aac18388c691cb0dc41ba8911236e249a353c5ff09ae19dc35393051406238447289ab114523962ff867711c21bbc0ea84df0ffa20dc4d5890711aa0c2432a48d586e20dd431886332ad51a9e36a86770da61bbc263837106e60dd40ab81b9037611ec20d88e5096a228c48388d511ee23cc0ea8353027618c435348e586e21b4c1ba81b908f619dc2ff88e102ee48d41a187fd1146241c47b8837060e326a353c5b31b15033606685ff022a23f4aa281150dde00ac01080270032067c92380970176239446388bf10de19ec0ec84df0ff61ffc40d872f0d4e165c4658177236a095445348e58dde075426f88050f3e1ffc39787fb103604540cf80bb012e491caa288e502ee27fc4ed889b0cf646d435389330b2e095450748e59c6e05da066c0cd0266239247ed54511fa26de05d819e93670dc41ba8d1717b627bc8db896c935f4e843fd48e5833e551414380bb11ca23f625384b113a523961b783731dfa3c2c75b8ceb07ba17e2066c46301992386a9c922b03aa228a066c6ef09ae0dc41b9837511c23bac7748cd11dde3bc425a956911464c1424d81d502ae06e40dd86d30cee1b5423d841b11ee033447948e18dde17fc26b836f06e623845018efd1e1626bc45188fd03aa19ec26f87fb1036239435349af86e63c2c1b78efd0dde17fc0e784df0ffa1fec41b881b11ca1a9c35f867b13fe195418488c691cb0a1c1ee8ceb1d6d23861b9837525a6239447089ab868605da4d3d57d114d26961a1929e84e717b413949a1886210ec4cec0d70835262e33e867b131525fe1a683532afa24b24bdc2230479257e37d85cc923f16ac2d689e52a9a24b248bc34326824ccc9a548e5866e05da440c2e101cd21861db8832908b07340ad818a8d5719ec37886aa8f0b1e1488c47c5837e1b9a3b2c0410a5a0f6c7098cba85b318fc16c427382020c641398765245919fe0b183288b8f003c3e083c68b7f2e8c59945a3902635d22bcd57d1235137613a82d905ae1b4c9a243bd8b5a16ac48f954d139d0e360e9830328d506864bd91b713f105deabe802b00421404013850f06ca0dbc284801906e20dd4430891706a615e44dd95510b8e26bc263899d02ee1f1447281cf034237dc42292c908424ee4440842d016626944d589b30b7e12a437c940d1c2e50c48d592950ff20e344d381370f86134c23d84070c5a1b4c36f863d077a202c2d189b70cfe123ca008561220214948e741a18b8e26bc3e288e5039e55f448b84b309ba1fe43e1895f135647e44d281a106e2554406b8373083616946ae89b30b8e26bc3e288e5039e55544ce41a18af226ecaa883710b8e26bc3e288e5039e12cc26e87f90f8655f448b895f135647e44d280d706e6106c36a91770341257e2bc93b913751f16abe891706a60dc4aa887c5134a35744d985ad0b8e26bc37c83730af226ec95d89ab02ee10844d084a509b61fe426380d7083610544bf8683100e558c4db86d50fd11f16aa887c5082a25fa3e2d57d122e0dcc2bc89bb257626ac2e389af2aa200ac010802700321f14abd8df68f8b12943e2441582c654ca0bbc5c7135e55442bc89bb06e20dcc20a89a502ee26844af88e525764dac4d5495f82ee26842e389af06e255441b98415134a55f448b85791376073c25984dd0ff21f0c8fc955282ef171c4d7899d06e255441b98415134a55f448b80cf0b66131c2bc89bb06a60dd49dc888121de26ac47284a9039e13743fc87c30e3a102409b838b134e46dc23d895f0c7a05dc4db50ef86de02c41ff48818af226ec9dc89ab2aa2055c0ad937b11c9171eabc8579137655442e380ef24ed171e2bc89bb277226acaa892df134223942568579137655440f090c70af226ec9dc89ab2aa24b7c4d08425134a0edc87745799102171c4d7857911ca129caae48818b8e26bc377957d122e55e404b91e70e9e22028f3c579015e2392459c37106e6551a3a7c0c303b24d0c26f45c78af223942e380bb2af1171e4d0857911ca1d3c4d985970b8d1d3eab384131349171e2bc88e52a8a26ac2559561133915e61b783730af250e44d785c7039622042158c088b8f55f448b83530b8e26dcab186eb2a8215e49649439135e479c36388b302b21d3a8f3c4c9099a26ac25089a49167479c0e488b2a3cf55041ba837312fe4b4c4d5815b0b8e)) (q (ReplayFast.packedGroup 6 0xd0430186eb06de0dc41b98375285615640e9862d0d7e2354973954508ce045423889b3026e12ac23d954913a118de37588a7285618c431988e48b4b55f445386030dd60dc41b9891b0b4a24b423e892726aa20f43ef940f00e2248c42788768b4b55f445384d7090a11a49bc88e48af3032445481770192058418385a5129632642bc45a58192058418386eb0a261404315847d127e25142d2873f0e861f6c41e8dd327fa104c4a645a586de0dd4233847d022a101c4a24579a46a129ca0b89492a8a23622aed34b0f321e743a088010ab2241c21f954514122dcc4ff455980560dbc00c8375092305cc09a8466887f0dbc1ba846708fa04544fa8407827635421dec5130a02143c284837106ea18c431988c3236e22b21dcd3cd21c504662d99430819b0c14a0b40c9819a04640648a07119209641b2c06f112d062e183817681931704064413f86e20dd431886332ae903260668119019224040998a07123e283450486eb12fe0dbc1b88375138a1584aa28467090a27f42ff91b7099219ec47c863312e1046606481190c6e062c6fd847d027e241c47589030ac2240c1b78373022e23bc2cb944922c104fe6fd81e109220d941b7837106e60dd4aa2813308ce217c08b93030bfe262c09f83bd1392218c4e089c3137a12ac2cb85f922c2448c8839159227a15642ae8789087e0ee43b543bd90920ef42cb836f080e44248838561095627fa203c3710af2101a1dec9db13a20ef42b0863111f115e61b984ab07b627fc2b0913e880f45841d69122827f045c4ec80af027d062e064818b114623ac03888728317169423e80c9023218dc6fd849106de0dd4aa281330af22124203846710be21842ff818b110a22260e98176910b0dbc1b888b7119623044638dc90ac2510420e88f909560ef22d2c47d0232032431b8491119e241c44d813303a2062a248c6ed0dd6283a0c5d545080e0dc41b99535037612442d2841b1182062c4464491aa8a15e442f884909222184432c8cf139201c444d48618a26140428785090c62230c44780711381217e1a681769093132c26489ee8af319f433d8601138601c4449449183be201c3ca881d0336058c0bb8361066e260c4cb94931325101e6fd84cd107622dc4e489c7138222144e1813b0dd618c42d580c503a219ec2bc880b24361f7c3e593610922101a2bcc34d06a615e241dc36f06e20dd4424883b0716217c43280711132218444d486586de0dc41ba88cf119621862b094410912447a42fc89300e2231a41dc5130a02143c284883a9093144c280850f0a12196c1c5883b91861a9e038888e8cb70dbc1b88373222118de1b883730826196c9be8873110a2234aa293c108fa224c4448637111d196e20985130056008428080270a1e142400c837106e601bc45188b7118211f4aa293c11186231c45f863787160edc255910e831701c44df411981920dbc1ba88d1142e242c09984670bfe11f44e689f90232284c9be8071113d046631886f30ac2194441e883b0fbe208ca0789eb2a9a47d449b40c9819a0dbc1b88173019228344688a17023205dc18386f70316227c9be8a1308fa27346fd89f90ac2196c6b2842513d5062e4ef80270032039405e813f86e636ea08cc8d1022e227c03889cc822f10ac43040c9819a04fc0c588c91412275c4248897019224b408b89e5019e16cc353411786e20dcc31b40c99092225c37581c92aee21941b2837106e60dd4aa6957d13ca0d0c1838737099a1e643ce87950f2e1d043a487931036354408b811904ae281c48f86a703520324390885f13fa4b4c24d898f260a1b4c9c481b908f618c44f8486186de0dcc604485f895e20cc99f93b30319212603889c48e6f0c1c9ef46a78dd60724abb897f06e20dcc1ba86a713fa4c1424d815703721b4c33b847b290227c2353c6eb039255dc4bf837106ea132433d815b035a4d8c40589710c6255ca0c5c13f06de0dcc23e818b07fa00ac010802700321a9a0c5c47d00560084013801903161a9e4ed88bf137a274442481768317025c23e80b32ab237ecaab841d031655f492e956e83170d0c0c586a70e6e217c42489c723be221242fc8cb23be21ba39bc89b23be283a353c88f23be27ca0c5c8c113c226fc42489e6827f033409f81770686073425b836f06e611f40c586a7172a025c0c6815702b618049828e5113de21244ff46a7aa5e05da300c37306ea49ca0c5c1770c021d1c3cb818a8c0305dc25b836f06e6327404b8b948317215c9ef413f82ee0d0c37881cd096e2324504830706be1e743cb8749103604fc4c795651f0a225c12c8a06827f0dbc1b9837525a627f468a933e819b04fc35388dd019a062c30081768c5f0cf492b4601896a1bbc0e784df0ff61d1c1b7837306ea505c18389ff25a6265ca65846683170dbc1ba9415096a1bbc0e784df0ff61d1c300413f8d4e237425a86ef039e137c3fd87470ff21f8c0668287119e21840c588c70cf6056c41984930c02233c4d586ef039e50dc01b807d027d062e1b7837306ea4b4c4578467067a056408a818a8c03330c0bb413f90be12d437781cf09be1fec40d817306ca03e40bf812311c21ab48e987350e6e18042be87cf09f21c3440984450c5e04fc1c889532391218625a86ef039e137c3fd874706de0dcc1ba886110de559404c88af25a6231c0ad942908cd) (ReplayFast.packedGroup 6 0x105601f80f924460dfa209c34116b50ef610b8f3686eb0064347869329f10dce43e807313010dc6438807311d10dbe44e807313950d9619e8bb286bf39ac86481811dd90cc60f981f10d2a0cc2179c1cd039621fa0d0c6fb252104661d783b12169006608c801903420064241811900ea2322162c1d925f9095e37c937682ef0ec4839411982ee04649e8418b875e0ecc842411982ee0d7c16282e1003214041b7850906e20bdc17588a9115a18fc12b8623023215cc179818b0cea37240769176823305dc162825711921bf40ed850f0a121404289837106ea0bac45691b711860d7c1b288b31182095408c88a686cb0064162817705d622b431f82f71152188c17087050bb619d21afc2c5116d0bce16288c910de232ca7586f90ffe4bdc41188a72a9a23042d58bd283170b1446488c111961bf40ed85ab281a1fe43ff92091046173410a924b03150b16181817684af120c00c41ab876640ca0d0c483138904fe1a19254827306e48b341358c7e0b7208bc23b267503268868e8d21ea0f9473f402b9a2a431485b83db21b1009e2b193a280430bbc8f240198032219400c802700422822013c01901924ee44ff870326fa4b7ca62842508fa37ec4ed89c913ce27d41db838b0cb500860bb86fd27ee20143cf885723c900660d0813f026a03249dc869906e20dcc1ba81ab236e095c010801926b21fe43e1802b084e10b41af802726b21ff441b877d0dea0dbc1b8837505ea18cc9bc9403058a19542af83b10766179430690e510561f3c992402ba6b21ff441b837106ea46dc37a836f005604e417a9377022a18cc08b402b92c601c443d402792da25a44b391f904a6239200cc0c92772068409f837106ea06ac8db82570042006443783bd115a22dc2b382f328e100661b98427085a00642b3835e80431404284857506c9006637a802b0042009c00c88c7115a230445f84a509b61ff43fc88370f863e648fc89a686cb06841b881ab06ea46dc09f836f06e237241afc8b726b21ff441b86f5116e258c31991bf0efd095e0bb837106ea06ac8db81a1027e25dc1b88375236e1bd41b793f70ffa20dc12b85ff08ce04541af88ad119647cc45b435f83b60dc41ba91b70dea4dd409b813908f6104c31692f084af195432b8633082506ae24281a1826a144c280850f0a1211f44e088c303424df435341a18a1e142409a85010a2611f446189c113e61584064847d138237ec0d090c7277227bc1b783730d4e4b7c21289d113c20edc32d83af21e106861b7837109ce372209fc13501920dc41ba813f13e246dc4b888c905ea06ac0d09571140e247c12b890106be1d0c41e85630cb10d7e46481c906e20dd48db8971027203241b78155022a046c4a5862708cd095e4b893b913fa13244bf813f0a2600ac1af894b05024a0c4c7868304be1b1c3c082c4834322241b9842713ca0bd409c93b913fa13244bf81a104ae24b4067871d02b605744808415131d068609f8795087e263c1b2890106be252c0bb833303410d960bb833528bd06ae1b288c8826b11a409a84848317094c453413588d2062c09a88a90af2228c2ae87db0f8603240158021004e0dbc00c83730ab222fc94588b706e64f649be8417119623042d581aa8abb03249dc88c70c4e00ac010802706de00641ba87f90e8a15744648467022a156445f84ad0e061acc345817724b222ba2aec6f51189062e2ae87410f32062c0bb86f71a391576064855d0c4e04ec1b78375031605dca0a8d508abb04d42bc88d90b4a252c49e855c8b4b03241b987032772252449f807110f24df496f94c5129a37ec4a084250ac212b44a183b7227515e609a80c906be22a449e80c906be15744a59277127e01c443c937d084a2534a5889428abb04ec1b783750dea075474e93750bfe50521afc36f06ea189caaf413581920a1c1af8135119224f40bb81db1d3a17fc35b449188c6067a09ac13506be11a4064802b0042009c00c8559117e22dc0ef93b9118e0dbc1b88373288a1adc231819b0376106c460838b076e438488783e7222504d61af828700560dbc00c8375026a228c23385ff0921156645b93b906de0dc496f95591bf620ec2ac8dc8892318c42484559883a2302248c287127a05dc37b8df886bf04ec180863102ee1bdc0e981a106be293221fc70125fd0d7e1808741106e055415686548343074c37b830106de0dd41af84710f32045441b81178caa17fc23340c9822e03244ac8a1711a20c040d085130a0218ac1b7837502ee1bdc0e994ed08cd104e4b1856112e9045e08b83530af2032428985010a1e142449e843f119e0ef43759371106a1244464847d1186132c209880727121572209c5ad0b66232c20988c089230ef49b8883d10021bac59088a32a8a231c25384da887f05dc24880c90af224f428985010c560d049a587990e82156421f89068ab34d2c3cc88370de2180c9aa855889230dbc2898501019218ac1ba8019005612422aec67b0c01045e2bc811722da55f445383011265045e2bc85130a0203243158117119e24cc2ae957c887f551421f89ff1412129c95141178af2144c28080c90c560dcc37586030b4a0d0431b954d0d7e18c4a3c9355285621bc41e883f11821f7c3cf93c927161e8445181a5119202bc96c81171b762b7a35fc5130a02143c2848559118611f4a1088c88ab3))) (q (q (ReplayFast.packedGroup 6 0x1f9c3f5877d0f3e4d948f2836313ee282c37b848114290d4606a81890ab225e40fc89b905d607cc0f8832902c624241988a01035e055c19586c9062e07bc11e80970ab60cfc2ae8f3906a207c418b81ef1fa2149c916918d0eae172e01981f48abb035411f84a9095a282c4ee84e9254e10a412d455b839a07bc0f8835b1f923cc4800879d245a149c3a4918d2a2a06320c4c1f303e20ca40b181af02ae0cac364855901aa156c2e581f90312238c1758d890bd607cc0f8832902c6238c1a088d706621aac47d8515005207bc352855d0912114480b46ab83e607bc0f88fdf1fa23ce47f783510afe020c3508767203a0adc76145eb8032035419888fb03f2145428185110a161aaca7283f10bd51aae0f7900f0d4a40322f5c4e911fe129c40187e5255d062606a81f303e20ca40b1855b0ab2172c0fc8331068626a4257818906a307bc80d418986620d0c4d484af068a15640f981f10652058c2e5823d06a206241798259016626c42cb899e86a307bc0f88fd0831307bc79c857f03e208f404b81f303de149c7ef8331135213240f981f10652055c1958677062e03542f584930fd61d2c0c48767007a03dc06381f506a21c6a2f5c5ed0f4a1dda2e5c95d0686236a2adc0d50b9607e42ad45cb83e607c419481630ab20cc44ae896b0b96236a2adc1ef0ab2156c14382e5061a3f922e5d3ed253d156e19881f303e20ca40b181ef0ab6238c47d86f105d60d743cc877d26ca23d47fe855d894e11f447f455b83de40040f78f310ab612dc34f8ceb2006117c7fb455b866207cc0f88329047a025c0ab855b13521bc4991455b83e607c4194823d012e4a7c2ad809702ae06340e488b08ab7025c94f81f103de3f240f9832903760cac36a831701aa140c3a292090fc6492c41989a3076a21641ee91970eea3fda2acc1f303de07c419583290da6504a21bc1ef03e23f241078f4285db07c4a36823c81ab03542e582ed13590bbe170835a85db0d3421b80d505da0bbc2e589e3099a094c44a80c503ae095450286fb253a1e743ca879b0f96156a21bc5cb0ab2035417682ef0aba26344d68337066a282c47f82530d5610da2e5c2ed04a6172c2f586fd27ee20143cf81f303de479440182e106060b6445545eb85da157426382ef10fe268c4be80c5069e1afc4d886f929d61fe43ff87c30ab7208c2ad45cb85da0bbc2e5855901aa0bb417781db0dfa138c402879f087217042f591e48b9721fc4d189b50dea46e43ff882324fa172a2e6c5630b9917ae0f981ef05c20c0c18282eb0bd61b1e16c88cc8bd709544b9443784aa10da2e5c2551361156e0f981ef03e216ac67d85cb25724aac2e683690aae146c2ad82171e9a3cb43aa85e70bd6201a35fc25505d91aae0f781f1288a02ecab6455985da09542ac46a98c5a0b7a353c7010bbd1a4e0f790128ab307bca4d85590ce634b22b8c8ff066a263226dc87f10fa0cd443840d585da136c2b880d5196e1b34953465b8aca19560e98303034118de2b281a08b4b075ca3545718ae2220c03788b48ae301cc03a886a8abb07cc0f88329065606ec36a8cb68ab307bc80844db85da095426d451383de38d226dc2531b1251b426d82ef086a49da26dc5030a160dbc26d81ef2add143e24183148a13140c28584db890615c2203c33729b90bbe07085bd196d0bb6176825905de21d21dcc5db29350bbe48c807111490bb626d82ef122a24d420388d306860bb448686550f3a1e543a487830a1e24a4198891322320ee408a829b0a11143e48a815b095e245c45242ed926a245420388d30686073417781f305da4f4c3ce8749057e04541dc8913066224a42578844877324541a181cd02b2061c04b8d8885db24540f981ef05c2229418382ed077224c2203c2ef03e6101c170855905ee2452203c935125e101c48689150c6e244c19b93cf0aba18dc489867d122a0cdc37d879d0f2e200440d86a90d5a180c49884831256129c2588929123a05949bd936710e9101e28982ef922a136c49a82ef06860cdc469863712250bbe49784db080e24d42ff89150df60bbc46986371226157433e86a910a21e7c9e781f305c204cc15c43b985b2243a177c4db126a17fc48a82ef1252143c2d242ef922a24bc26d8407126a17fc37d8331122619f417783b88a1f21443cf90e285df0cc4489867d122a073437d834d096a12dc495891d0942188c4908931099a16ac287890f0c660bbc403879527a5143e48a834d03e607bc7ad89250c62201c3ca87371149101e28a85030c56101c28745a5895e1aaa203c915126a24341a085030a2a18ac2ff81f3005207bc2d288d30c6e244c33e86550f321e5c3a0877d103648cc258891d0176229417c865b121e3d6c16c863f124a2fc420381151bc1196e48a88a505f24bbc23f89248cab24549a588a48c6f07cc0f8867e8b4b245497a893489b71694497891503e607c4929825b09b608f2300c4b324a916962af825a8af302ec6c4455f83e202bc11e455d83e2165c11e80bb1239156615d890c8a2707cc09982be8a1f120c495450983e63b5c7c0433182de0cc226dc6fb0b82025c059825311a6244c26d83350a0307bc24185771ffd136e48e892b11a6244c2599496887f072488c84b50f0e200497c440987161f0c3ed84090d8a4b62216c475256d109e04592ce882f31645a584af18a1) (ReplayFast.packedGroup 6 0x31c2b880cb01d60cd419f893903ca136c1798021299e26520f2c1f303e2007c92980b3130a12cc0c3c2eb01cd03ae0f981f1003e494c06380cb01d6237c18c818701aa07cc0f780ef03f23f720c3c0c703e607c400f925311be0ccc46b85710196136c1798021299e2412065c0cb06a22572065c0cb06a2236a065c1f1003e031c0f99253066a0d444ad40c783e607c400f925306a20794063895b11b6257437e80cb0e0208f404b949709521ad4344896a81972574300833112c9031e0f2822501d607cc0f8801f24a6089c46f824112fa03540fc81f303e2007c92980d5252e1804134879d130a06a406180cb018e1d240c3424183e607c400f925311be079407580d503de1af42d685b3048226444c3825912fa08f416b809728da1e741ec874910b232a47fc83c91311089e0f981ef04ce3f5c12f80eb01aa089c0f78f31003e1a64800852706e2168440c875f0b950dc60f8823d004a07bc00b83d919723fea134d2972416091a133c1f901a908960ed81cf11c507961a8896f01d603540f981f1003e494c4c68225044e219c34c81ef03f23f5c798900104d2099c12f852701aa07e40f2821d006607d43ab87590e1a13e440980cb00a216c431a859b22fa1dc42a0418783de3cc40f98fd7003e1a640f281f107b208f48008097016615fc293818710ba168407b803d10261c4a1a8c01f01aa08fc0f9850b26321adca1681898c4e4f92075c0d503de07c407588e3135a062419889b1133e16b42598f2b27ad062612c818881d70d440f981f1003e494c06a8437066a23fc0ed86fd06e2096426d823d012e51b496d88f1083e035406181ef03e203ac7a38fcf0e5e08341b9c79b06c50dc601281ef03e2005c198823d19723f3c1078f4686a307cc0f8801f24a626340f981f1003e494c46f835106df07cc0f8801f24a60dca1a8c1f303e2007c929897d01aa09644c88351066226121a8c5ad039e12cc27093d701ce1fe410a881e85e71e7439880d505db07c49f691b485af4a5ca6e8894804f132c26489ec803f007c01382590661007e013857906e20dbc00f818990fe00a6039899a803f0624013857903e208f404b90af07b2007c94f8029086e16140418d53231208b2014d0e30f2a1e0c3ce8749253e0bcc1b581e505ae05641769119250212d40c380831aa6225407b87bb00da019c38940278312009c01489b9133e0d4412c89b10b2e1a4a1a8c9b901aa08fc0f8825b085e42bc2d489ad0dde15641a84029804e062401480d5047e096c0f8823d015e42bc217c1ef05df3fec1078f768053009c0c4825903e208f4a3685a90051009e2f5866105de10bc013836e85df0624014c1f104b208f404b946d0052282c177855d0ab500a604b80d50de200a42ad855d096248f4443455b8ab64952330c9b9004e17ae06a823f03e2140612d833b81de08f2013c1ef0a01007e0c480d5047e07bc013801f067626e4471855f04b616a4280c5db2add0cee19d90af0abe0dcc19b836e86770cec12c85008a130964284433b81aa08fc12d837103de16a418dc5db1ffd007e0c4801f06360cec505833713190cee18d90af01aa08fc19d855d04b602bca9981650bd60cdc199948312ad17ae4cc84a71311157685782590af21574258836e8abb277419b898486770c6c0f8833b04b208f42adc6fd03b6035404b855b066e253c43e455b81aa253c44e433b8636035411f825b215e02bc24a833b13320d04a41893886770cdc50086fd03b61a0c96187e30ff2137a18dd0af137225f44d6833b0dde156449d831b290512560b29532803f009c00f89b911c626b424a8559896215e44cf449593721bbc0f88351847a0c6e06a8097015e1d3c43f401f804e062400f89991212282c94b879503e24fb437e84c701aa0d4c0f981ef03e20bbc8bd8e4f1ca639540fc8241063625e4354880685df1bf406a80af247a227200fc02703120bbc6c48097092a02ec057801f005303541a8898c803f00a400f8025002e12c4443806f117d125604b80d511be23fc25888ed016633b4438448186060bac45542ef804e062406a81f1047a025c92a898d11fe02bc1a84027831205cc857802705de12040ac897d258a2632240c18902e642bc01382ef09021e7487189ad092a1bbc0e784b5240d12560f8849513591206400818902e642bc01382ef090247ac4d644818e9207c4240898d092b4fb4931448181aa07c416b84b5096e275411e809701660d46676889485df0624177433181aa08fc0f88bf704790bbe0b990af05db07bc7ff85030a16120c2ba42d78de205640f882d6804f06240b990af1372266401382ef24aa282c176842f06dd0bbe01390c885db05644dc81f114221bec16bd3ed1ba9009e0ac89b9039a0cc44bc8027254a282a013c9b9039a05cc17789e9004e109420e82ec804f0d5c4dc81f30a0607bc285802703620b7c16b86d30cc23ffa177c1cd01aa033c2d9835303e607bc9868be90f9a04dc3cf82ef05ad009e0f981ef1eb627dc06a823f0a1613a436587070e1250b450a8a1105c218c401343319372073406a81ef03f20bac7fc835b0f321e543be920926ca492c4fb89e906a228041e489dd09660cc21a8c4a9066311f4505418981aa07cc0f8833106560ca42ac86770d92055c0d78163031226e44bc8a0112120bac0e681f906a212042ae84948903)) (q (ReplayFast.packedGroup 6 0x3dc2f28773101a070c40482f50c15045e29480e901ba0f6422b8dcf022e00d48e187a9101a527c3518d98822f00346c082a11b31042626784d115c62b942538aea81fb0bf417b8ad280ab045c26c4053a7de0f5a006c00d03ee015402980fd06ce037436b86cf09a204242308453076209041f983f50d5e380c6f98ddd1bfe122434f8c52848306dc0df81990dae1b3c17c4109801a07dc02a805301fa0ec423880dd07b20154029851f06f21ea4406800d06ce133c26985eb0b021214325821d1a7a0424120860485f31acc17c45eb822a1b5c36781b7037e1abc0cd82f8898b03741ec83790f5220343d6873d053617943fb860d02e61a6417c447180aa36921b3c6e50dae1b3c2f5853d0101003626784d3001a19ac242434f8912377217cc4cf09a2105c3f084a9094e2d420bdc52b0532528207fc5e30bca0be4692400d801a015626784d30ce61212006c053001a0844029800d00aa0d3c0bd85810d8e03fc69e82410212343c1b380dd07b208ec67f92371a7104262f085e302123492120c6a31a1105ee6878d3d01ba0f6408a846704824fa43d68d030e7a05ec3fb434f81ba0fd46904055836e06fc1a78471194e01540c08115033234f406e86d70d9e1344690845307de1bd43578d390d3e2d92238c21100a50d3e02982111a7a343c6538055022a210423382f9a7d2340a171ca43147e129c520425d8d562d42120c51f007e470a0e1d1b3007e4c420d6c1d308e105763398314822f1a7c3518da881bb4f8408b80dd036e06fc26886bf18d2066c08a868103aa04ec0ae81550e821ff412086ea82bb134406e81170d021bf435c82f90dd5045e06e86d7099e06dc0df815d17fe4f8437081170339057606e84cf0dfa2efc0d6815d14f506b626784d118d61a0c26a8c6309a6319c0e186dd04b2094c6378b87183a16ac06783330df60bdc17193cf17ce1e549048783048e09748f1415d81ba133c26a8c63018a1344635815d069e1bf45df84d318ce131460e833303ae0bdc1ad879d035a04ec57946fd836e06fc9ed93dd0dc11bd668d84891a490c066f28c2115aa0c045d346eb9836129c61146818d022bc2370c0dd099e134435f8c7118d612bc5ac46bf8d7a2d6c2538b568d7b12a425a8c6c8d73037426784d1079f1a4c5e140dd89a2135406e83cf0dc21ae435e8ded0e9a1afa370c3e109aa134406e83cf0d7a0f6c6e2874d0d711b1e28e85211a79037637086d701ba164411d86b88d7f0f9c1f08db28d7b37fc1f08ddc8d731ae465f83e31bd91ae61f683e1195d037627e84d109aa48441e880dd0d7237141f68cac8d730f9c1f48cbe8d57514c59a46a9a78a2a4c19b8a948c433d741578ed48c2b188430a83b68d2b179429186a10afe1834415918d0ee635aa1e2c52f0cd20f12349cbbd177e12ac5e3468d8962495233bc2af1d9111c609d84708cc3354c3d787d48c6b16b40d0405b80be016a309c16f0d2a5092308c4b109c118061ea858b0d6917ae91d85490101172e028921c8b673e0414d8f508b63037c0164009a5364664a7a400180020024091458584aa4eb2135c5270f5a1e9c3af88131c0e13dc143869904d515e607c84468ae3142c2a4854700c600b22afc6db0d9a19d22aec4b124f5156e2a485728a97152ca704019803218422acc0190c25150600c868c82d300640b4451780324ca228ac0190edd144e00c94ee8a23006496b450980324d7226dc01925c1120600c924e886f006435c442f80324812203c0192305051600c8144805b006401643b78032145a1b8ce2d1c950dbe34f84ec86a3468434f87270e56203440c860d066313d48e3431b807a4e420dec1bd0f89049e0e7812685e71bc420342ed8de23e2a16bc5ad12bd0b1e37993fc858b0754943426983b647a2133c52f273d097e18594a484831bf49fb422783b60b1a112c08b2a7907c6211902883cb1bf4a6440d9820e1ce206ac019047e035406c4157806e52ea093c6ef0f8d032e199947a8187083c7e740218a4a166200fc021003e07bc18d842e804300842af80ca805345ec16f4027815e520a00fc0210abe007a012c42324ed007e00f8029024d007e0f981ef003e0b8418183050d8e120200fc12701aa007c8f2879d0e620bb200fc12701aa07c400f802503f208f404b91b503ae1cb439792090f36215435e8362804b01cc4b0401f81960dbc0618333024e008400f80250a2207940ef927708460f4c95d802702ae05740cd8133128d079600f870123f6009c0ae89fa818715e4010402783e607bc7ad802703ae07c411e809701aa030c00f835303e607bc98c943b0ea1049e00c836f003e032c380802101aa145428185110a1621fc2bc91fb29ca221c44881e5044e46b444a9277084608944458319076e049a113c30310d508960f985db044a222c1db905904223d5a112c1ef0846225425288811e5d079644381f30a0607bc00b81e506323f847ed83dd070e3f620f2c8870a0607bc0f880171f9a3f541ee83871f9503ae37c82c480430084450807511d1008601080cb01d6008601081e1003e079407790c683cb008428481ef1ffe07bc2898185295903ae00f80210e06142c0f8823d28da10a435a86b70daa14f42ef40cb81aa08fc12d40c785223afa010c021018e238c0f981f1003e494c4be833929a224ea010c1f1047a07cc0f8801f24a6) (ReplayFast.packedGroup 6 0x7dc10282f5838a0bd2433d2c7090121966f7929b26da0e8a431c6c90daa177a41ec83d15a60c14574465da16a085c7fb4417882e19745a884a918a521860f080f290bf05a424e485d9ef6087486b485b987a302c621941716850a16192810d0509136e1ab8407005a06fc08682de88a30bc45f141b5a14208747b441419832309c5f18c2902822e02058c0b103ba06d492692b501e6114426d48498a3e212242bce1b10ae0bdc17f8ada90af05841848305156516ce1aa81be84ef09dc2d946b1803e006435848558e02177c36a86b490a30b747c682de909f101c1894849976215a21fdc3fb070d21061f9939a907f0c241818b3e907b0c241818c168c870d5c1db864306ce50b241dcbbf01ce2e9a419d3d115c9207e40f8e6888f3003423c81be8e9f0c543a7481f87ca45ca407d001042e4372404d4f5074637bc9b64801840a2004101480387460e94400c4fb27511fde23082c08fd730f46218b43096a30f492a8c0a8fcf31043018c428fc3052c324827505bd1f6e3548aa28faf018c28b47d595d62b4c54b89a515c51f3660593d118791f2632182de89a3133c26845918b220eda3e3c5290a5a52647e346458116106a26dc0d109b5071e1aa81c3038e19123e2d07d075e421a3e1c4b516711e969ce84668f1317dc10147878c86070a14dcf6f1e9e0a6c754477d8efa0ecc74147818dfe11c23bfc4b524dd1df673983b11cf5044e089802c8c8b1a3c1db46418c8219141db4777896a2c623b8c1d51445134626884668edf398c72d83e11cbd191e3238eff075e3c12323c3b307623bda321c6470c860eda3b5c58b03850ba61b382e88ecf198c33881c28eab41941d790668ea30234071474fa73212123a6d0e9224d06ae7c183af03551cde3a690ca8233046439b90ac8e9b0ec485d461d8d161874a74474b8412145c20381be8e8b06ec3a1c1b303351cfe36986c90ce91ce679d83148e6f0ecc85e472da0e20abc76c46d78dae433a392d0bb075e42c238ec0310c9911e623c83a48e370ecc7be4713854e3e02383c10700591abe3578e490a36391a357c5210a4e3a7a217c42f0d5d1bae375875c8dfb150424d46f583061a9459146eb806e1cec39492308dcf1a9435191548cd319a42ba8315062615147f946e5a3aa0dba370d37327591b7601c94e68daf0abc77646cf86ce0a021ebc49907ad1b1e2e9943287af162c1eb46bf88be0b0235ccfb11f5a1a947bb4327864e08e2359c5230d3e0dbc69a860e86eb0d541ba81c2824b03e40c0803702121cd4092411780fa045a355d1d90b9e4f2a131c03704c64eca348cfad03023902341c2590aed197625a84a7169105ae0b5816782ce00b2305c7c923d516ce0a1811289473b2c2d98eaa879b0f3434884a30835181699f92ad247d17f6296940681ab035412845f780ba01640df45f58376483c8bc85bb083117be08885fd266917ae01b8181235d17a6294926c8bc30a6c40445af811e06fa02dc2af25790036006805a8a9700342a54581801a3c3a29fc00d233d0c86006832089b300345e244d5801a358a269c00d2879134600685f4899f00342f744c5801a538a238c00d29f511460068dd6886f003476643a7801a48a21c5c00d23ad0d9e00685f6869f00349a442f9801a216a17ac00d2475098600684368483003432e41c7801a4782081c00d0205070e00686e6837f00340e341b7801a016c1d3409f8016001404f4123a6a21afa08bd27100721c9207fc50709fe15ca074c53f09f10376124823c8103297451c8a74809f0044972400d801a013a02acbab175a129c5d9400d899e134c2428055001a1b3c36e80810ce9015607f8461001a045c0db80e901fe118408b805501ba048c0df826119bd06fe00680dd02a6360c1f78d84836f33d40a98d90822f03fc22f86cf0dae1abc0db846101ba133c0df84d1153606641fa81c3022e1a7c6ff41c381fe03740df8461036e133c2688a9b03320fcc1fa80e9069e2c12074c0ff08c20034229845f01d21b5c36784d309aa373c6738d8702a6070c3578aff16020e2c57541c381fe114c22f8e110d3e383a091c0ff08be1b3c36b86af08c203a400684d309a213542448c8118a6322c1c58d811bb6336c15385e30bd21f5c8e6405581fe117c02a411781fe03741fa845f1c0504263d787cf199103fe07f800d1afe086468740ff8482070c0918463022e03741ec84cf09a612143258d3d01fe14a41d7803506f247bc3d482fd101a042434c8604848308640e1c12308c600346ca81c31a0e0aac6bd41c38246118c0068d950a52115c6c3811701ba0f641d783790f522034a4f86a31af5048e091800d0482119c9f4811701ba0f641b381c3199e33dc66685290bca0a3c8e187a9101a16bc30641c3a7d200340e18d951ade0ebc29484c483874fa40e182a7051a35e20e1d3e901ba0f6426784d309a2070c07a80f708a235e42f083af02a614a48d9926b0f5205cc4068d491535070e06e83d903860be43b982f51c560ebc0a98be085f31cd440741c381ba0f646bc815303850bd62f288090a5246cc0e187a905ea3512091c00d0482119c9f48d7f19ae371c6b882a701ee179417c815302461cec41791cd1b890d9e01a82f98062335a08bc1170483199c699411781d236bc0068d8101ba0f646ed8529022e119c66d93e923660a9c6b987a30f52))))) (q (q (q (ReplayFast.packedGroup 6 0x294a2c8c59118310206354807500de02024b2c96504b517262e4946a92e32ac455e8337156525be2b191f492db1a4c5e8496b82ca1272142cda3050925a67c7820f20150a161028789050a0bd24b3cfc5042e3cfa2e4d2890b911d8615f84670ec21e9236fc03b1c810a5614a94588c831b4c36d86df0c8116ce2d9828092cb0944749916a91e73dec75581811c751b5e36b88f31f660ab475947eb92061faa4b1c093064608e249fc21f1c8d162e2c591808b3b24fc2ce49618432087c7de495fa25243ac1d8910a912f225c835495d975a2ecc58a8ba90c162dba0dbc00d037e06dc06d802c8b5f4d5c276408d811a16ba4adc10709a925663a6877d07da0facaa1495787460e942828e1e82ef062c0bb40218d3e00824a7c42910a91f5e8bd819d22e21f5a4a6c47f0749252e1f8842692934fec85586a32145249e19189268c7318ec31c49478e0a007c1ba84d4873f0fc42c391f0829305241cf49458afe09b2268c47f09a24c2a322c0850c89250e1f58942804300841c0439f81be0e7a444d46f290a28ea1a2c345111105de0bb907a928700ec5fd49418afe2fea1dcc3b91e5d24fe8de837c925724ac49f83e907d6428a49fce6307ce397a49dce6d1cce42dc1f690b2925f15540e3444b927624bc1f3844a927b04ac0c9800d005924ee83e90a307b64232227c44f1c1500868de8020927312bc6464937a0f608747b1493584aa4a6a499cca3284d185e30b8625076d24c605a80a90a2124be83c83e120e924b626980bc925741f483c83ed1cb109b6293826d03e9232e46583090d5124a67a9828f1f1d23b681e8f63053241fa44bd06507ce41ba094c12904c10dfe292889706fd1f6e09982d50571120600f8355038e1b4c240836706551aa635487db15ba0cd456848cb966223b20b8c01d02e111464658450924f163434b42dda9ea0b7231cc6d30c721202492ce61043a38e2453c489114d248e20c80df25810b769cc83a31bde153c16e42518b7a038412845f78bb63a120b8c01b02e217da490d42d2325183e28f8525214d18261078fe489df183c2778608923f425410e8f66923b0aac83442e585ca247455982eb155d247618182f11721246e1078ec092333fd47b74917828604d248ac5f72581244e960801d1c3924462578a8685ff386c57482ff15691cb63968f60921f22c4853490d82160a0a485d3c723e123e659788f90ac623b2484d46b06c630b46494907a912308a47ec33306823002476c8ed17e60cf461a434591fa30641a28b34920b167c11e49039886302c1a18b429203305c2b18c1491ff3004611833516b523f61a0833f16a123ae47583a891f74e14a6c8bba91f32cbc2b18b3091ef43748618e6f022e3df247ad047052e3bb2479c2ab28e91b5e36b8f7691e308ec1ff48efa1fe0a64827441388262e9c58c83431785128e7c484a28827104c6118345166d104e19f841291db2cc459f48eba442152a474d3b5233123962c2823c912b13ec934410b82162252471c3f70832389246cc18311b123860b292b291bb3b8c7b5829720851dae3b588dc91bf2edc9e88ba491bb2adc1818ba68b67043408585b304fd22c663988b091b7161c1ea48d98d4a1302172c2fd05ee0b9455f48d79f0e35a4720476b85fa0bdc56a45878b0e1daa46ad38f07a9234e2c3858b0ecd175e0ee9264852b0a541558f5881fb03f42eb8ba48f031e0418648d188e20c32467c5670aca30c2360c6c125d51e1e1ab8786919b4324747817f1e29232e18182eb1591142631f850891931a940c293148ae7141427e8572918f2a7ca2a8ad8918b058c44548bf917e4eb2461d3b52a624eb2460c791103122fea98846c916f531c9e88b348eff1dfc60748b586862faa459c6d5083122c66208563187d22be3698850915b488417a48ab896a2c2a454c8a905520a4476948a9a0920a5c77948a7907246246a948a585564b721bac70506e91a5614a86948d7b04cc28744f78a4e13da347c4b30d7917ee37d927e84f31a3c13c43cd8b760f322bdc5f30af50f1615983c4850b17ec14242f583ee0bd22a8c5510385171e1b585c686430d5c190489b867a45fa284d4230a11224e15482ab1dcd1d869e393ca8903007c24043738ec20dca421c843112522660ac93408ef3226444d834106862c722ebc303156917462e885d7037909c66de877904e1228e61184b5166d228616d9423080d227e69a859a913b0c141818aaa91372eb41a28b3a91332da4617833f17a11446a118510912f46f42cd4571a12e41dc1f3909288970f7484541458a8a151c242814508f6112c2b84895821a06fa443c3030d52221a13cc2790655224e56a82eb158522461f2908a88a3114456e48878606221c568488f911e22445d6833917dd224667e833f173d223e59d8cfd16591e963d282be86cb0d945cc40cb81962fd22c8c33517f912062408590822f0f9408b488d83aa2b52445c08f0471222658b8ba506862eea443c3350fb5221625884b316811bbe37789af09bd190632081c2824f0cf409348838d76191c154811887a302441e848818bee47da43fc0a7015a00b243ec457236d21ee3aa86a114c521e60e6836290ef08641098f3090e721cc43ac21f04323df2439d06d043a3d821aec6f706b921c62428649283d21be88d81f48c2b16d42db86150abd219e5ba886690d7) (q (ReplayFast.packedGroup 6 0xf8487c448f87ce44b21e3c583091e15e48c783c6911725d44da832889b72d4451f8b428863120c18942cd85a20812047c0ef0626023c15f827505960b342158259047a094c07680f10dc606fc52d832681c70fac071408f862603bc2188253003e0afc7f8941b047a012416582cd01da03c437181bf064e023c26d84e5140d10c612c82bf04a603bc11e80ed01e20c4ca0d82cb059a4eb437181bf064e222c28284fd070e0044218939714b71adc385443184b22674272843094a708749654865a53621920eac1d51572074c5d64a4d88c20ff2520c01f026128fe25b84ab169128e654b834315a5285e36293bc942b14c41c34a1399e20e1a508ca111f520ab47584a1185560aa47884a0f83ba4ad40cb4a039d223ebc5019150941b454c1d8911c94170ec474041d583aa076c559480388fa200a504cfbd07623e5a355c46708ea1aaa503c25908620524242490d921a0b7a493c367124e070a4c2c345247209e2451cd67043a085c75289668a97152c1d44279914609e419f8984940b1034048449988360246048849903790c9e04781bd0b1a0c9a4c1c9831769280e08b912e9403158432b46218c42418c7e382971e511f1e3e3921893ff07bc030802c93fb3ec44fdc21d22a127e65ea943293ef3164a268c1893eb02441e949618cce15da0dac9610369126624c83d48427087c109901893e72d2ca268b3488f7190423d410d8be6043213cd4671669041608282788da31b445d049d98a4616848de91b28eef1ddc259c9d909651dde5e18777177d27c60c290a087970f2c1fe49ef82ee1aec152895e93db435c10b8ffc903f032c7ff40c9821e032415592ca892f185c29a410f903e39c2029c10f0122125c02949eb96fa091460649e9a1420ec484149e78a3a3f0c2918fc48a3b148428e851b1f8d12ce59184b317a123be5d780e71799089e477822727e5267e74d8fbd22c2045c89d4907916a267c4b344a5894a4f4439649018ac24e0a467cc0527a21f0a13cc279076d1cb64678900894b241c252872c920f159c2b18c5486a3148c1a848f58302130a1b2c8f51eb20d947bb44a58aca315a113c4a5095a2f1a0ecc22703b1074611389e703a2298247ec8fd120d279e11381d915ad1f0e3e18c2a93cb52b471a83ed203d038e0718e6e93c725e47b849e1905a4754a7e47718ee242d24efd0c9229e453482d8695206d277609992ce8ee3442c828902d0d2a4422367c3e707ba3c2a0ecc1d90ee109f613e86ce81c7085c7274085810a038a4edce9b043a39124b6cd4315291a4e83f829920790f3e1e7896c8d1f131c26584cd18f112964778b1c8227145c08943cf879e1a4c2528bca82471a3c0918b5916d212ac5b041678652379c0b34551840a1534910855093b312c425b8b1c8aab070c2aa854093af2e9c9518bbe8ea304ac130424f849e1d424eacef3043a3aaa4e9c21b21f5247e48f821f04323eba4e8cfad137308748a549638542363c8b7468f8d1e26e2284c30b0a11233637c92668b1f163c4b147078bb606422ebc0af0bad0f5e04883d683e707cc38341458a1605123a5c6f925ed1bfe0f7874a8cd314bc334460181161802358c6ff0d61129e4668b6716da129c5b149cf854207b48b749cd85424b448b749cb912606140c18e2e9273087474848e98176520a1cbc013072d04c6098812b0059233649c84b5095232421afc35f1199224e76c906b0302395a13fc8e904a10436140827f021a3a2a130c1f7038a0982396cc9327a230c2389c4a516090a8639689c705421c4c75542a185420a7c75e472d8e5a224c7b782ad1d5119063658640923b2474a3982a1054a3dda44ec89d16fd2476a39891d1ecd27267b092bd20c9271e151829d054a3bd24dcd44313712716532947f14b60cd452149c396162a7c1a18ad893830ec488b498f9de23dec15790da91df4fcc25284b316351d0e749916b131d0d7e3a1835e8b6316c420c435591de3e1a13ec35504f926064c08118915f09d4457832a90cb3d6c43249bf8e7a04824dec47d261526ee02484da927b065449e49b998e212b464747438306061471845f5883217d43a149b58376106a47ac8f505520a4476749b193622eda4d9ce33030206147794939927232524d8cab502c250445c949af8626213c16f413d978204f24d6c1df1357067473e888a935302a44d3c0b5005904a60fb81c50251266e164820a91472e6c5d28335162d221644288a292eb4f1c6f383d4864b0b2c1668325037a06fa45ac21d13351646159897484bb09742c888b5062e0cf412e49a3982a31741a18b4c933f0ab475c499b855626661079020932f120c2bb47658eca434a4cacf7d257a42d22dfd53f06660d04568436585263aca065c365162616fc0654993a19608747bb49918cd6257a4c7d29b0406153402c841a86cb16fc1b28b12931b2c3425a8aa0901716b440545b181b616c24c5cba7166e0ce45f64989841e40524c3cd4d090926161998b2890fb4a6c43e8ff09307302c19f8b429303257c15586ba852b0a54a2b497f9fb2083c7a9497d9f0e083c8024979841e3fda303c52b0c0e07d23c3cadb161a0d0c5504273a20643d48298273205d081e74982070f0d0c960df83251219101e20382de92ef05fc74d497586560ca44b9c6c9265922b645691f68ecb430c82490b50eca3df2354cac100de) (ReplayFast.packedGroup 6 0x11dc27281bc8f17102c4ab460d961e2dba116c2ad07d61a84306400386320a4429386a50afe0d243c5878f231a1d6c116800303e91e36154803d0f191d8e14891ca891f123c89883db2299160e2dc93471245159e29283dd0ec620e2249ceab13aa086476c87071dd90a7e298945c8513188ca464263853a0a2414f8ea6831b0634181818d03a6096458f86fb04a651ac587879b1046499c1a2418d957a0d0c547415b895e19ec0ad81cd0f3a1e5c3a48793103621140c692af0926160c73c80f904c50cd62b3833482af0604157873d0e56055c037812086a70d4c4054ab587223f0a558c1c5008a0fd4496490b921608f252bc01f047602e40b341c596f607121abcabb1aa107161ab8d2f042e07124b6c0b32735240648093b712d926d619c8a5686af2dec5fc8d0506ae0b944da8bf9038a07dc1dc80ff0cce466a4dacb7b17f226d468249159ab22452490c549124121e637d8878946f2a3c0378a368be317c40398075144d053e0a8814f243501fe2059180809b013403f870c955f1a7c8644aaba1ae458c350916092ef25dc0c181811cdd25de4bb90d6954701bc57249d9a7a20d2a277c6a109da34d4277460d8c1a13d44ec4a939e0228f253ec6a31e451836291860d24c23a1a2f2d18d0ee617946b5489f8a46227c30640e986d203a253bc2cf0f11282e01980311d6527ce2d682468b9b1bcc2e649eda3b60b024e5c80d237526f6164857a93170eec1f683912296301c89043bb9c8e0eec2308e32929300140fa43bb88be3a8441683bb08a63a621ddc75b101a0abc2f191cd1d350e464c5852703ce25241f283dd07c215f41b583d9220a3a6c022846108a6117c9f38f2122ae458c01e882d05d2178c3ab83bb09f21f3c3868445009611a41c88a132241262e4a483e11f7925264a48e8907da44ea4b8c5d5087525264a490f107ce44ea4a4c9491e1a3e9422d9137227611948a08033218647145cb952a92933e941ec937f2282114c89d91370d3e0ba42568b5285d3542c8d440d981b20ba22fcc01f0bf123261f688c8927b1c0c92d41d980b24faa0e8c1d109ae0762127c059049d22de45b89f291c706ec4714909a3ca2422489c913232524c6021893c840f07bc103459d8a4a1672010c3e70041244637986ed18bd24060e481cb039a288a47fcfaf07623e4a46bc8772951224e61984b5167920d64e588931cbe05fc770476d8eda3ebc28f8f868edb148429690fa8e871d0c37d86f118e91d0e60f86ed18451b6675e86d90432087477381911e4d198624483e10cc11c4e6268c390b2e313a36cc6d9043a3af236ccf270bb63c6a368c28706291b2e14581a68d6b282c74845bf8b7e25c234cc4b512211a0634084b10e251a3608c841713d905ee350817a8d0b2524838906b0d3e41ba32bc8fb17762e945db868d1769028e01d80a28ca702ec1ff4617841e3f2a0b5c01f02160a0c192816b25e50c961b383248c030ae423282ba8bf305ac74545f591ae086c6cf42f585ea0c0c1848bf285eb2b3c1828aca859b1b4c36582f50599169e2d381a0866b1bdc1829394866717d44c5833516560ccc58c4335866a0cfc5ce45f58bea534447f45f58bea516c59b45f586861db2108c259032108360af8576834f417c0d38fe31ebe083410890450e0e41820d3c1a70bea418412a81911ebe086482241a7834e41842fac21d1ebd069e960805d0a9208140d3870720bd069e5aa92a120bd00ae2fa802b0a2e125c0d3893707ce06d22fac517034e177e853821d1ed900ae99085df017602bc28b94d1092e00946058c3d14ce09a40158c3e8bbf02ec057851729a2125c0d380251fa600ac21d4517a9a21adc30d8856826b18fc498917b0269125e22f86b6885f17d48c041a7a9a6069c2bb440981764e6a1e8c6f70ca5069e00f87010d6a145435b852f24a20ee45b5954b0cd100aea22802b0e02007c35b86b50a5e14540afd251077100ae00f802b09f613f424b402b8e021ad438082550da61b6434586870056067c8bd823d12b608e416d801b04060ee2015c6850da61c042ef91fb017602d405486010716009421983b91a9e1d0c20d88a1037606cc6c7819a804b120c35b9277137a4f0422f85ff04b2007c012931f09ce1c0c0b991fb033e511405a83d12a96066c36886b52632133c0dd815f0a2e1a1c2ed8619005617e4204847d29a210bc0d382011201102653e80731881069e5ef86170ace521c32b94db034e069441a8a79081229da2fcca5f060f01cc605402b8d3217e401580a5007a0aa40fa875d0eb61cec3c7834b005617e405282a929a205840908307062a112a4ded31f1526067a30bcc0b14ce30e4a3b8c40885f1c0c30b842f09fe26f2549d2771526007c20e931f09ce1c0c35b91fb288a02d40cd86b50c0206ec28b868708360e8430b46cf8a62156a2fcc5f90d9e3bf41f08ef89543132c2648c6495274c7c93b8a93136e10d2549d31f24ee03bc0cf4a65a97a470a3ebc01f0fad298616e91b68b6700d48e143d1a4220f440cc412fa0063cc414c8fd6809304bc0244325864a16ca486c4ff09f62d72480c34f1219169648085a494b7108c8f64a0783a618c41838d10936b0d5c4294975908613743b5488d8afe08b23c2c78521c51ab61628b6e85af4d4c16b41db83b630740e98af283b7076c44645838de21ab22bcd0fd21da))) (q (q (ReplayFast.packedGroup 6 0x38241edc21d1a450efe1ed83bf2a4638521edcd37043a38821dfc0d10bc60cc417484c9099654342f48d311a324e946038d1287330cc41748453072a464406884c9099633cc6778ce519d2178c2f493a519ba301c66c439588c20cc624f80d1066200d422d84f30bea0efc1cc83951bd60f6c2b7439585d2034426484c7129605cc6d386a3055612f41ca8e06877f174419880350bea034470c8d9d0cde0aac3ab92bd0f5e1f3c1d7950f077e19022e8c331006a116c17483d907e215bc70c80d31bc515be068852923861ea43f884c9098e0e6425c86a31b4d13ce198803501a213cc37585d10f5e1f3c320950f077e0f642b78e0d085a35841078d36877f116c17480d10e260e6470683bf1ad91c4e1748e191c0a034c1df8de28dd70cc401a80d10eae20b42fa464181a237441cc8dd88beb034469583991a6d13ce0688ce9073233ca198c49f05d207bc06884c9098e32ac6e18db90d3e17a46d884f30eae1fb425e817312960cc466a44f383de32ac17480d11b8636e42f48db10d3e127c26484c70bea12f40b9894b19aa13cc32088308beb03446e187f50ebe17d2279c0d10f9e543c6db870f03de32ac1748dc31b7217a46d883f119aa13cc1df8dac89e713342658051073613cc8e682af1a1919063af83308bd30f84a7f449f85d207bc24f85e88beb544c68643998a520e6224fc035093e0ba22f4c0ef195517461d780f323a217a22b7c0d10a52470c3d487f105d2034ca848e051bc6014c6e8449f81de116e068852903de32f465a839987ce2994a844331905a3432069c0d30f724fc2174c0d11bfa37d41748db507ce54243f887a90bfa347a174c0d108c233842648d1f05d2114c6f841ef83de03446fe83991be237d434f85f51b6a116c19882ad1b350cc634f83ed098e23d43f888150fe620bc19891cc879b060441682af0dd50e666fa83ed1a7d07be0f780d1141e00ec29183eb23861ea43f889150f5a1d7c695951f1b3907be55d84531572283c06881ef1bbe543c3e987ef122a378a0f7cabb141e034426484cb098e0fbc60387b315421c4c0f78c6707da381469582e92a3507be21983cd03de543c3ec87d30ebe1fbc48a84611a5620b467441ef88fe373402b8d5503de0e6470485310a9219042a0856f0ba2127a1ccc4cb07311c4e23e893d07de283c26684cb0e26318463e8c450b2e31ec12c8a8100e22bea389c3ef0996108c212871300e629e4542859715052a861f784cd0992132c2638abf1542321c63b84231912165c24b8c8a957f11f455f47b38f661c5c3f8950f122a381255fc4c9098e314403a8b029577283c0688d0d15760fb46dc4abb9b7254243fa875f2a3e365a55cc0d1141e13341f293370f7a1fc4a848db907ca133499b87bd0fe2542438b950f08a6381202bc4cd0996015a440c07d099a13244404a0f941e370c2308cf3006e38640c08ab891030f8ca8088809573118467980d108a634dc70682af2776543a029c47508160e94347805309ce0032507c0d1141e3834a8787170f5254a470c4a0f9c32034426484c72a520fa43d487f109760604a88491587da5422462c21d1a191126224868e9103132426383e32a0917d626484c72a520fa4a5f445b88b6338224accb11bea0fa46da43bf88ea1e2a1c9d1d107250e563af87f485fb1c3c3d1935e85b700ec16d40d181a234ea16dc525241903ce26684cb00a20ebc1ca40d387ba0efa068c21d1c4e380410c87071b2502c61728b5510ad0156057805529060b9202ac7db10ae18fc1298ab9015e077417080550ed602c407684d901a2077444081b902c63874491823c81a302bc12981dd0a0a26ac11e40b183ba283c079924d256a034406982db122a07cc02385f480ab007c05884950fb62ae41298517015e0774170842b118a21cc99e81b50b7e0bf41818054918b08f40ee8259122a15cc46247db815e0b8455c8abb15821f6c55f4ac183ba02bc9a64abf8372058c16d82b5033d2aee0998ff0957302bca4182e1026a215a547caeb0606306253bd3391f1d0dbe1f3836e947726d41d184c502c6488250bc1d7253126d600683a4913328ec4da8a46866b075c19a4677904617ea2d3c17704f10ce619c88988b43149c0fa8759102613b42d385a0824b3fb47268ec11fd204947f7431d9f6a060475a429b85363b5c14c867682b3056418e49d5843a359a2fac5f51cb907160e28a76811f0714047416b838a05aa4d3c1c5283102360e2808c8a9707142a54325838a0c92493c1c5124d22060e288808aab07142aa4551838a1542496c1c5125924c60e2893092b707144ad44d1838a13421cfc1c5073d06de0e281b691d707144754171838a05c246dc1c511b5042e0e2810a91a707144694587838a161a3b3c1c50ecd1e260e287888dff071437f400d838a00322c0c1c50b0114fe0e2853e89ab071426a44d3838a134a267c1c5099d13160e284c492af07146ab4947838a334a21bc1c5086d0e9e0e283a686cf07141b342f9838a0be2120c1c50481040e0e28102838707140e141bf838a06fa103cd4f040d0a2e14582a31da5248e0e2808d0471202e339880a908b0b2c16494050dc5202e15883148f4307142e989468f2f52542b08a168f27518c3d08c6e8b17073456a447983be490c98e89a7033d11de00a827b114106f60e28de908161e2c219858b08f2) (ReplayFast.packedGroup 6 0x106a05ec09f0c464dfc101801d19f209f433f887305ca05dc47d409f8cea1cfc31f886a80bf044402f807f832a064c006801f015204c202fc1110e0a096402f809f00fe010c00f8cf9017a24cc22b8089010e11fca67849d256e23ac1dc82b102cd027e00f863b0736027c67c411180be120c219847f0f164adc12c89710bb6044400e8cf9074208ec0b994d305d21dd422f845312d60efc14482a107450efe28c85c10ece487c18b83bd050e407c7ff8f4d2ade15fc2cd88c106910ef61d1901f1ffe3d34a56956f116a241c508866107790e8e1e794ac85d31c1400f83b90cd64d6c3b3854109a1044602f84830866104423f92b70e0a0e6c1d484fb0eea0ee433582e10bb6096424189710e0a007c11d811104ca0ba415f84a311be0c347ff82df03720ca444793d1113201c455942e98cd611fc192830b0ec104464d480a9016a0ba4088846685d30afc203830c84e70184174405f883e253400d801f04e6017c498804e80bf11fc13983bf0cd60fd420f83f1129a017ca7a83a30d564db41864273877e19ac1fa841f07e2253400e83d90e0a0c2c23f944b04e613442e787a484e719cc335828729ea192c2e082b10476115c80f8fff09de09cc6758966877f107ca7a83b8876f17540e1407f8b0e0fc403f439b8da618f42a543998386150446d4395a8d219621c9c3e71f590df634f86a521710d4e08487211a8d0b8e1718699151212a45454331891e15e20afc52f0cce057a17ec52923850ba60a4843284f746f427b426d804609ec11c426589ce078a10dc0f101da042a0f7cfb10432425a0dbd203081a3f9a002c00506a5053e002814e833300148ca416d800a4e22080c005100d03ce13c81ab0d7605dc32388830e9a15fc01e826d01a3086c1c84057864a128a029c52f099e0eda002c053000a0344003c5470a7900160028d13000a374400280d1020200140298dcb1bb2001c8c88dad07ce03442fe87a30f9e540c0b6405380a6015c07982191b1903ce10e805780ae06640688d311a4603cc2318cc080a7014c0ccc1ef0731014e068846300a63854677819908aa38220ccc0352a061c5c3d48d011c41014e068846300ae0f6c079805282db118c66c410188aa3732079d249158d034e00f893080a7034426484cb158e1e8c3e78443020203d4665857b0592014a04fc05f003a010c0c98195036d00160688455013e07bc00283af1b6d027e00281ef00ae36dc69182fd01e5015e22a80d0800b07bc00280d106620014a8187d10f62015c6a5809f1e0e034204fc4cd275e36fa029c217198d001600287a30e1e03ca002c4c90996014ca818443000a0e546798d0119d1014e3e887b101e5001e17481990992131c1c983e9000e027c0c084bb0fda1fc43e787a92a063a1c06984951bb2014c706409f813e1254069839519b2102ca3e8cc7042e33bc23e816c800f0ba40cc83e9072a0344132800719de33cc743837d0f45001e174819907d2133426484cb098e060425d87ed0fea1fc4387872b0f524854275839b000e4c221c9c39519d2066417480d108aa3814a8187170f523a1c70c437d8e1e015c7838cc684cb066428f82e900760eb41c9837c81a70f7c1ca82e901a2034c22a845a81a70e5417481990076034c1df409f8992131c04f8c51099a31fc24a8265084215ba132c4c9098e027c628819905d231ac1f48265092a132426384cd013e31fc2058199075e3742132c4c9098e027c1ef8c6a813f13cc263809f04ca127c22483c8893f0964263849f14f511261748265098e026461e84c705d202640388af284cb027c2e084f3072a12540cc82e9099a132426584c7083e2d7c2e882651d0e250c3d184f50f9e110467281811c09099604f8495083e112204fc4f3098e027c13283c9893e2d62132c09f098e17a41328af300ea30f2132c19905d20fa46ce409f87920394279849505d2066401d84cd098e0f642108b5f19061744292809f262e309422484cd098e13cc5af86c326e64704601409f899a131c2798b5f0d1e0e541748199007603442ff84c90996112474393730f461eb4601847f0f9e1cac642809f04ca226c221818119c90f262fa819906ee125421c83c907f917d621d84948bd30e54174817f030a33a22e8c39505d233cc0c08e188adf01cc54344f3872a067a1efc19905d20f7c1f48de2893f066417483eb07d2386224ac495072a338224ac0d1092a11546f844958332540c3e987ef06ee0ba426484c7092a54146fa445b8992131c6f18cdd2a0e377a0ccc0d108be06621dfccf31bd6220470c419983320ba46dc8d97030a370c1f683bf0fea1cac03980a08663118c66a4199866207bc66a82e9033236e40c0845b0ade2d0a0ccc1ef1b72127c19882e9099a132427981df03320594623841d187615be1f68dc289e70cc46f084cd0992131c6288c4902ca269c25fcae500de29ba24fc0d108be36d222dc4cd0992131c5a28b4b09422d22198c0d1066211946da43bf8992131c0c286a5097d0cc61df833101a2176c6868219041e35f46a5854923fd0efe1988399918a36fa1cac46301a10cc623280d0820317b40808bd885d30344174846319410ba606882e90f461f3ca81845519650ba60f78cab007e32d46808cbc83df117c068c1ef05d20cc4a9081ef05d20e5465080d12a1a3292174c2e9066246442298399077e)) (q (ReplayFast.packedGroup 6 0x456c8a28fb5105a301c1d68757226a10040be431d8712117c229846106a60dd41d083a3063a0ef4603821d1f410ef67898fab079a452218ec45f08a611841c4835306ea0c7410e8faa863b117c229846107420e241a98375074601f42be851d22d208747dd831d0d3e0eb420083c30f821ef43d7872b0fe2204404e84c301ca135c21d85c10b310eb640184328747087472143a186a60e841c4898b07c20fb410e8e3f180e39021d0c38906a6262c4ed83e5043a0e6e7d68c071f450e663848a5a86eb3edc4c58e991e3e455c1e6915e86a714c42a38a150aea004423f939285fb1e0418a42e9854a1b2a141c4a30eed02c614180b0825b124c3508a7c82432abc86640d592da007c174853123460f640229191050e1adc20480ab06a6526c80986c704760bbc090812d0562035417e825b0c961704277412185de1a84a4d8287141619cc2bb85c109da205c40c873b0ebe47147598fad030604840378a4286a714c42a492510d9e09546e087f685fb15d42a289ae85d321048c8913322aa453c7d98033050e3504169c6a5219d09f63c481650aa100de01b818106a508067b781b70062429415082c120e2060c100827d211e301c84482d31cca067c07983ed21550b4e8c890a90d6e1a141d88bba84fb0a8485290ab0d0a3502100d071214a06dc1fa819f21561adc37a41ff81f233220dbc1ff1dba06dc754820f1d82549411e41ff9d52080476d8ee1036e38bc1f48edf04fa17042ed8ee51dc60eb486087a7102607fc276427d836e38bc1008ee11db60fa476d8ea9075e4b7410e820f1dc63b042ad852f054108061008ea884cf114c9b942019dbe08042ed85310ab6246a0ffc6a51db106de0db8ea903fe080610e8ee283ff3b7c33392a0836f06dc76d8ea900823b8477283e70db20bf43d6875f238a3b620dbcedf23223b8c10e8ea880c3154c03086fe8283094c1124131a29a1a848a7408585c20ee404282e10262214c12a854923ee006ca78853d2ab60b0411c8129047904c642b80858ba6176400f82e10ad615b40988375028209540db80850ba6007c1ba85d90b02245c3d041b785c20954a1682e482830b8414441318bb20b84369863f04aa21ac1dc40f3968601d454c40df855614ac2f1952b091220ac41887cf0ebe252422340bd971a0b5c617405f817a103c21085bd01de52d42dd825929820964383826701da03c436d80df19c6140402f80f30a9a24841698321124503ce2ab8131050e03cc4ba887710861f6c19940f38f9a1f147b2887b006603ca098c76b0f9a3ccc3e28f6514c61d54020887b055603ce2d08c2281bf43cc383825904ce03bc2a18253017a53040db842103b6037c06481d481bf0f641608cc51729017e1ec8433081a1c1c07782592982017a05ec25904a627e202fd2cb043245d2016c02d00be120c219405f817a0504098823b0baa176c079802d00be0964211864501be01142308775197213f427f87450836242c0ff864f094653cc32b41ff838e3ffc03a85be838f23ec7ff40df884602f43318141026208ec2ea85db04aa03cc016805f0e0a007c30c8535038e0e7c20d81c101be0c340ff892f05be256c8ec83bc83ff47dc45682c90a0a222a0e3c1310bb614d402f85d5084602f4331814104760954079802d0e0a096400f91dd0aaa266c0e387511265071e2e084a30cae1d344af864702321aec0d5857f13c1050635b81318cd602f601680bd077103ce2ed862301e600b402f8259003e185424184330c8a277416040f381e60c2c2ed81310e8a188c24180a902e61c1423f825505c20a1c016805f04b21704331843312e2106c11d88db0ec2121c3ba88010a323ffc80f94ad2ade3d342bf859b102e20643f9879113b212f2098c62308fe00b412c8cf9194605341328ab104761d82079c47f061600b412c8043026604b467c814d04ca24b2042c2051226190a016c131017202ac38285d50c7e176c21483f107ea017c016866b01e61442016c13129a618fc2ea85db017610a41fa805f0e0a007c29a8675061600b42aa892f01961a32016c1310c7e08ec2ea85db017610a41f883f5010a00b2098c255047617542ed80bb08520fc420f83f507b2017c382864b0b82025c09886b70a6a18e433a82e1061a0a1c23f8761022a071c102853703fe050442e944713ee2654424837c828322dc12e94c70b9e4f443ea877f028107fe08c874d09de257a0e3c01f0aaa24bca5688cf1ffd04c609881718cd60ee2098c5d50bb60fd421483f100be19ac38280f2810b1c140e18259003e08040f1808509fa156429a4085803e12042a08170805b096420f8255010a02ac05c80bb08521c1400f802d0262080c16782c903c6295c4a394d3115904c621483f107ea017c38285d501e5021602c808481e703cc088c255013d03ce08880f304aa080a079c4630c46007413e805d0c3611540e381ff047603cc2e7867f016205dc09840f38b8215444b580f310e5071e12a82048223187c311861b003e18fc23181110022006c00e82011142071c2354131882e06d2088c63f003e186443980ab017204c423b802c817b176c2ee8255013e186c11d805f0baa096400f937f0c32188c30f80bd0c7e120c23184330c8a21cc088813108ee4f1c4d48123036904c647d80cb0c8e1aec4418173135200f40fa80f5234d044602c82010732) (ReplayFast.packedGroup 6 0xe448b0404d844e2742025c28700ae0a82022c00908c2468c22984fd008a012c4b58e0b0daa10bc2298e0b0da6118400480ef2a9654dc21d802d283d012e2308045009a468c27e91f10012117c229849700964e6c031806ba19245147d68175229d018e057850309fe01ac03c954b0e8a09542ea85dd005a106c219847903be0074031834f04fa1ce47f880b113d101368d184fd23e2002422f846108a6011424b804b0a0613fc9cd80af0e8a552c026806b00f209542ea85dd005a106c219847903be0074031834f04fa1ce434b8ff1054202c40e181610d0a18b45d98335149d01ae057806b00f310d48b5825a80d7552c3a282550baa1774016841b107a10cc23c81df00c60d3c13e87391fe20a843428bba809b1464026806b05a6310c1f0913280d71a7c62183e1141642fc784864d225501360be9114808b117c35b91a30a0613fc27e845308c2117c9cd80450012013404591f102820f4c112937301ae03bc07d8419037205a436d86cd00c653142a6941f1fe219d432780cb05062172026d1a30a0613ec229846108be4e6c0228009009a127442f849b037206ec0318cf90d9203bc12994c5040a3fc436b877713a1013602591a30a32114c230845f27360024035804d01be01e410e8eb680f3013411d821d00f1037e1c88aab188501e60188fb51f823ef47d18f4b1e8a3e5c1b680f90bc614ec04181eb0b9501ae02591a309fe1464229846108be4e6c022800900d601e47db83b11f2901e6229846108be4e6c1d1406b86da08ec0be80ef197233e403c80df01f204b409184e709ca134c0ab816b00d603cc55a83e107623e420bec73711fe28340bac5e3077d05ae1b6823b01de32e467c807901be03e40968123030613940ab806b1ee60ec47be4157838206c41438d7702d60a82096ca0900d60aa44c7406b83ce00c40fa87570eba1c3439d806b0001037e36c8493025a178c06f83bf1411037e06f83b11d8e198478640df9e06037c75740fba34613f4004808b07a6089446a80ef1165012e8d1851908a6118422f939b009603ea026c04d09b612bc2568c42809b30ec51f8c528013117c004846106a601348d1851902ae012e0ba944700963c9410e8eba8097012c38e8fbe809700f4326804a82eb3f1c10e916482af114c0048fb906a608748ae4153a53652b20a8c2a905561b620a7c461033d01361a984530012013407dd15d043a3ee2026c00906a6013495b901e809b0d4c230804d0012117c234814f01f6042610e8e9e81f7117c0048453009a11841a98469029e45a423e815302ae01f41f1848902a21b6407d80f9030225ac0848c3b15e21c84038809c82a312241f1807d0bc6054422087d30f760f0420084331e31055e10e913e82a7117c004804d08c211a41a9814f180e27ea0a8c5e301f2055c825414fa2d2279c7248fc31d763f1c0c080f90bc611143ec87d10fa61cf439587110f761fbc2f5811f02a2053c7d38c071f61053e03e83e309120d6404e83c1098212ec27880710c06522c2b440fb9d461b640c080f307c645546039142809b00247df8353009708748b0400988be114c230817d001203ec0258fb30db23f0460383ad1f5210041f0848927ea1ef43f888d91f01012e229817d001203ec1b691a30a320d4c23085e300963eb47de8eb71a4e0e6c1d680f9006215f42008f7b04760ab43508b8f1e961c5444f882b105e07ac04181750b8a170c026870d09f21cec1e380010a72053a025c45302fa002407d91a30a3211840258c0702a5012e229817d001203ec8d1851908c20e240a983ad0802012c758871d1ee9054e5058eb30c9a3dda07dd1a30a32117c7dd8fb51f561a7c60383ad1f4210041f0823b1e92545c9d3404b87c203ea004c45f08a611841a9817d00120eb42008c070d6e054c1d1831d1d960afc025837482a7117c229846106a605f400483ad0802301c15082c1077a073c35b8f1d22b6434484d86a102a62af21dec6b7077a0f0c8b1821f21490ef616082a10097301c025869f178608741c8431d88be114c230835302fa468c00483ad0802301c28c83a306ea012c18e8493077a54aa18ec03d0c9a484c7ff404b980e1b64025821d2281012e01e80f903ce01142be848927ea1ef438b844308d2284c02585c701060c7411d902686eb0dd41e1c5e310ba0efe8dd83bd90621d7c33743a3839e08748ab41cf839e1b6489c90d5063b00f415493b0839f073c34f8033043a350489b41cf855e0aac7774009801208748a34009801208748a9400993721a7c1d08b53202205cc94d8141001105f61a9846108be05f40e789d1063a3a4410e8e40863b0c741d18eb3251e3dda1d1c69f29220e8610e8f16863b3ecc36c852701f2312c86741cf82fa0e84230835308be301c1d68401063a073c1d186d90302067c07943a38712148c34f80fb0746524410e8f0c87473ac49478f74839f0e2435781cf1c7e03ec72541cf839e087475041cf8d5e0e2407d821d1d1103ee34f85e30afa12249fa87bd0f5e203438b87f1102211bc2238441097213042cc863101f6073c4a9431da2d2276c1b6831d13ce3ef475b8fc11f4603e42f1857d00fa4cdc3de8717088a11a495b8f3903d22f3a18ec31d06eb08748b1431d863a49c44168299295a06d49098ed0863b1d5c3d79337043a44ea0bec46108a6117c18e8e971e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x14ca174007848214bc333862b050e1154231845f00be199c29780070a7a15dc1069251078a02c497681b10cd102c61ff83f7011602c405b9387028902c6a78854302be0f64058813f04b9057e9b988e3065104fe1ec930f19d625f2058c7250926255401889e319d60dec2928f431ea23cc47bc8f730f4615fc2f680e880bf199c341853d0a86199ca788545000e017c23180b10bb610ec27284e7086a04fc0cd40b180be14bc29e850b000e199ca7884632a96115423d84850b5215da02fc53d0a86199c2a2800708aa25842ed805f03e254b4242405f8cce53c402f859f230208f202fc9610bb6079c29e824112c2057c17085d90bb617042318549000e117c11d833100be216c50590810ef625044be405f8cce14f444a84550b2202c402f42418cce00642bb4189a6320be201bc0f9006d00660c485490d6e007c00c92930b6a09020c4c3b903121ada120c01f0a2a09020f3c45f08c617dc0f3401980324a4a1a6c6710e150cd65be93d117090cbe8b183b122490c7e164828486370c4c17dc48500124bea029c5d900a508962b2863480b3080c02c822485e70acc2f742d3875e0ecc82a42c7816a02a428442a7808a053a100c33f05f50716008801b03f614420b4c3f5008904b6241816904b2120c2bb846108be011407281b5054e0714a6188b1036e08044928f6b025a0d42153c259090615dc0da8045066a215c49283ed0bbd0a7648f855b29350a6e1438962851b086449f427f8a420c6a134c3bb1d3d08de2bf837e815b3ec47208f471f5a3ecc82b91870f6d029e14d80a7054a02b20f4c99912cd077687187e52561071e17c868b071616dc35841c584b215dca61890e83771b849da41218242433a0d2c4110869057600f8193015224c43a8813308c611840dd86b70d7a0694242815d005a3724431823b065e071a0d2c0af017610ec05780bb0376069424241bb88ae02a400f847f026624c48db8310834b065433884e90ce60114231801f05c202a435b893113a237244c986e718b229d460c826918b9036616480d882d7046435d829d02ed059e20583fc82cb118415f41638de625ba0abc1b9038903a60f480e88123161c04841418df6055a09fc1bb09310416174869281d7161c50240e1803e0412060c01f02cd02fe14389cc815b0a3c1538ea6814f1b640d3828d053501b636094b280c312c49174055a9e653da002c00515e60b1c02a934f15aa2be409f80f280ab0b1c57c8ad5014e018419b8acd045e2aa4036800503b62bcc1a98af501ce13843a58055144d029e0368ad5000a4954579406d858e2be405386a500d9029e0308ad5000a2bcc1638af906a62bd40568a2700da0cdc0538acd012e08bc0758aa8815b2b540028af302ca5132030c00500c22b54579944d014f0b1c57c8ad50682520c55b406d800a2b54a268af280c32b540028af306a62bd41638af90dda22e445e809700c2164c0578a27014e02b494b923d234a4b343ca8aa90d021a6c0d480c1017e1e0c1288e230ea22b340368493063e4dbc0b5822a815b025c03082c715f20d4c05780a701522b541a08337156e2b340b193c7046e0ca41ea827512c9029e513800515e60b1c57c835315ea2bb40a093690d4a4612030c097000a076c56a8af306a62bd40308aed0b561ccca598165144d018604b800515e60d4c57a8061155203ac0578a2680c303842de8251034a077405680a701de0184a9341a584a21d440d28ab704fe00140ed8ad515e60b1c57c8af10d0219ec07386ef05c217fc160427f86a6289c56a82c715f22bd47118acd066e0bcc7bf89510f3506960028ad515e60b1c57c81a386825132002c00515bd040697481a30c09001600280d78906530a002c483000a289c1a98af515aa169457b400595aa0d4c57a8005084a2bb42d5816509062bdca4988290f3e530c1ae400586a62bd42418af70ac22b540b2800501e6162c16b8253155100161a98af509062bdc56a816503c222ec23e94c515de1b24366882115da035c20c8389256e04040024165858e2be41a0833706862adc56680f30266175a080c1651c16113c4ab800d08ae21fc6f0400595ee18c41a6835315ea0b1c57c86ed15e209fc33d8aa9000a16b43ef810108e61e540d282d2858f1adc3138adf15aa0d4c57a836129860c5401580f310f21e6441b858b15ee1e5c1638af308fa2bba1b0d4cf0ed62b541a98af509064c6c579435384b217c20b4c91f02d2526a1a7c8670d4d0cd622f87f6863b4f445d341e7833e079a16cc18d175d0a8e151829d09250b4e1b0929d02ad0ab642981768197032c14fc22f0479014e2e9805280730a7c02080391ced0a7e36f8f86850700d4019802f1c7909f60c280f2844b4a6c2a6841883cf0d7c07941cf87da03ca0e1c2bf062907061f78432832f124c81d82a3051a3d420bec67302d105d643b860882d703dc5dc41698a6249420a6d20f03be54dc908819682832b5457a8a2723be2bb202fd221086d005e2ed8577090614c43838577053e156c1c380170ae6144c00984330876017c4ce83d5002a004433384530cda11fc9b98141029a0b644f684d482af1bdc3788c96828303c40768483037e10cc50289a0825b0abc4e3820081f7095452240cd94e629d45378a5d019a28f206fd0d7043e41aa058c49d12e6126a03cd41d10a5018e4e0914a80af) (ReplayFast.packedGroup 6 0x87489f845f22ca0fd408483d901ca1b74394875d105a1184792410982123922098c2110261055612c9201182904c605683f51cc600bc1f7908d07b20394230807d214606dc0c0809d0e421ebc3e7845303fe427a096c5ab0b5a2e2a08ec5ab0b5a2e2206bc11b01e502b606b807b0636035c22f80ad061a03c4331867108c2011400b811d025a1884164901e825b005c06b804508be11843388663015a03c403d843300120c3408e916905c21004072812d0f9a04c433283ed295a0b3c164895713aa03ac7d141319c6a09a4164821d06e104b66bb82c91c6a52b41f680f4823b0b8403d843311be0c34170807b04b2047441d88ef295a1594167805701d6255a08ec0f729d21a24923822681ef1ddc47083ce815b035c185801701ee02b4a5640f781ae0c2c170807b01ee045e00280750f9903de00b80f7008a0fb40568e3481ef02b480f40d780f610cc00b80450012117c06b855f133a094c229819a81af01ec00b82fb1e5e02b6129880080f710ac07b80d704b2265c03d842b025a03dc056807b01de1094241885305ba256207bc0f700f603bc215812d125503de056842b01eb01d400240ad84a610942158259015a00145c18c37181630fc044838d0f2a482406ac217249502b6056848300f603bc41e892a815b10ac03d812c8137294c049c39127c5022612c80051706302c61f85ad0ca901ee241825301de10942158313062a0a1c272807b01122dac1588865012624145ca40938d6e0c5414382590aee078407288b1047a167c04989ad033a01243eb8589059a0c9a049c0f3133e23dc0c2877d1205022612c857701de109421580e5033e08f42cf8b95116203cc4cf8977136501ee230845f00d3023c18a406784b200140ed81550e821e643c98c1d04ae307a031c6e70261017628d8fb080030004009c46102f1004611e801b260d000600881790002247ca4d82550d9d0006008817900260174505823f202209247a3800100ce018c7d5828706ca24348d183d907e63eb44538f9e80cf3d1c0f58fb11d66390482b807b0ed21ca40318fab06da03e438c80670d22026a031c2870bde11646d54001a02209247a381eb1f623acc505823f00c6390482b807b0ed200047d5808900d203d407b8f59137a02b2034c73b00d21c62044d01106d210b47c9406980d21a4408e40018e760db407c871900d20002031cf471f623ebc28d804507e63eb47cf8839231a204435c919c8027282c008806300260e82035c2c920b9004e8088249047e004c4fd821d00d60aa4865406b843a15fc29381f50eae1d748c6873b0456264c8a5800b2719018e008805d84aa064202cc91f000e05f2009c21d207100460bc806b00ba007c04490111326549400984fb09fa14cc0ec91f7040a08ec36b8ff10022006c00e82c90472015407285d7256a21844fe8985065a48e447f86b50daa063408b85b112b9004e02e8089202254944c980130476016400891f729460e3c28283650472117c15f80632a32096c07285d72a4e4ad445f89852472280c2b282d880c70e3c0e140598476117c35b86d701124044a928993033e0fec9d6835f00c63fc402c826708d9018e58b8b23141a1a8c03140898a620354009c0130112024c1fd40d580ba14c400380d50aea53c42bb82390386151419183a681ab19cc02ed49b123e38a48c980070a62007402e82c10d9e49445aa863f0f4101ae0bc80d508be07bc03581e7a9ae41a2035c17d0dae282c0f384531d66148c5058fab0c9a01aa0f3c52303ea08643ad81b7101a2e3c229909082fb3ecc10c909881ab05e40f3800702fa404c17780d50d4226247d940d583ce001c36b81f101aa08f20f8c0070322096435b8a4f00e62eea0bec17d02f1079e80881e7059208142a684fb047a468c059825b2a320c4a0f3c1e7047a2fdc02241e790c60cac12c8993047a011442a89b7010105e67c38179043a43ea0bcc00721fe3e1c0f89077054a079c3258179205608ec858822921f907c687e81f103ce192c00390ff02f240ac7c3823b216208a673b80390d42181c27a918b255107c600390ff1f0e0abc1aa880b1df5079e87e800721fe05e48158f87216219bc3ab8773043225f483b82491c52464c166801b05860b24827826f062e08e498383a71ab505e687e8f8703e23e1c01981790afe149c85881e7050e0ac415b81f5209e43fc2f2875683cf05e4120817903ce39dc858815d00863e1c019857f104a0aac3ab85e503da413a0f3cf870066079c73a918d0eae087487d800721fe209485841799f0e05e40f8c21920ed05e677d817921f608747c3417985c2079c2bf8f870a4e155c00390ff055e20b43ab875b0eb246343c78813045242c435094fd0f1a0d1c2d681790341079e0f3907704323e1a0f3c28d03e239dc0f38107056204fa0f3c2f921fe0a3418b8f871df620b418c87570ee6079c4be43199f0e20b43ad880d273a43dc5c790b085f30a3418b80070be60be483b82b30c9e52da17ccf87000e274a146d04f063242c2120c46321fd07c604b897a83cf0b0c16485e1209d01b625b806c83770a34492419b837608f20afc32304790516a5789188193015406485f0827f0574a1340b7a61e0de2058cb35169e2c9431983d11abe342a02fc52710dd014e0188eac800f199c950845f00be23c433392a1003e199c00385070a1a)) (q (ReplayFast.packedGroup 6 0x8da033c3770025012e1bb80008063001c36b402780f6012c07780a100620b840338433081a009c0878116804f019c050807b01aa10cc2dd840d006219cc013825301e203bc056804b0676026c4d5841280cf03540188673015a096403d834d0142094c07880ed01de009c025832500ce02440dc833b1186026c0ce841280cf03c401380ed015a096403d8031069a0c9406a80a104a603bc025808f00ce0246078802701da02b412c807b00620d3419280d50cc60c3405081bf05be0244a8e89a080cf03540188673004e4eac17080a104a603c407780ad00f604dc0ab8067022a228c07b89d6811f198c339810f11a6023c0df8157101e038c32e4031809603bc050802700621dac5ca80270062028403d843301aa03bc025840b01ae19b405840d7814201ec219840d0816009c01880ef009602c4013803105ca03c407680d508e21364129800707561354191833a8063028403d8031022d0356013885725420c54050825301de012c03d8259094a519405ec0f5011102860778027009601ec12c80e507b202f406a80d7062a4a842528e6120da41ec307803523861eb439589f10141035e23f80bc81ab11fc42b40bd803e012c077807b017a0ff41e584850842094c07880ed004e08f49d688bf02de11349b9821b05020c840df84570c7e051c4dd40bd8842012c07783fd08da0cea058c0fd12b21daa034c06908cd02b601380ad29a60c52056c6b70c4a009ca698857006201ec01590f30d6e17fc025825908c606dc0568421016612141068835094a11548538e6120f64274530840300ea02c2056c00501e602b408d831c815b001406b8bbe811f03ac4fa406d82ee237a018c04b01de24aa013d4d104a601b4013808f015a00c49e886f900f643cc05e84df0ffa1ffc41b882300f603545bf88cd182d03562b183950d8a173205ec07b21e60964442842101aa1cb425a812d24f100c6056808f00da009c03d90f310a6042401888850f86108430980d5107a232c25a80bc8063009c036808f015a042403d90f30df2137c3ff8823024e20fc184889d186a00c408e82f4824f2a940b18ada82130c141818787131a4952056c06d004e02b40848303024e2ab497a8a8c824f02b40848303011e009c03d90f300da16b40938005269e15749ea8565151d049e2d68303004e01ec879806d0842049c9ea92550aca28e4547412786060bac54d944d110e173c30983b5152211443058ac4821302b4013807b21e6023c03681090b5a049c098855d027a108406a84b50b5a1be426f93d50ff208542b292092496303209ecbed01e600c40024127821202b4047806d004e049c098cadd058a2a3a093c07b21e6047425a80d4823b16b42ae83170df2137c9ea87f9042a159490487e313e6492c12181a9044621649e392af1821042605682e1004e01ec879808f00da2c445c08aa5096a0bc45bb863f00622de413a84dd124206d2018d1eb0ff6206c3a384b5067a049c33e843f0c5e48cc2ca8031244d02b6013807b21e6023c03680ad021204c408e8add044a2ab2098d3d118310476162931b1701042601384b527a2035654a8b11058a2cd2056c06d011e1be4013807b21e6137c402879f0ffe208ca3580ad154a233403b40ad80da023c37c802700f643cc26f88050f3e51ac3ff88230ff2482403a8b7d183216b48fa855d0fd6108406a8c0c811f01b401380ad021201d4047410980da009c084815504b2495418189c28213096444993d1060622ac54f40ad84b231745a68ae7182a0c0ca0b408f84b2231a036c06d00f6042456b406d84a601ec03680ad1612009c8798303171a089462c406d815a009c03d90f3011e04c41818a9d023a0d0c036413180f6523c2e485ad0aca094c5c2408f815a009c03d90f30b2e0474181808f084230f41128253170d023e05680270b2e0474056838d0f36208c3ca9209060601ec098808f189104c6056802700f643cc2d585fb0342094c06a8b84823b01ec54e800521c610843cd8ae50cee2bf2084c075182502b603d8259160e01d462a406988fe4f2a028c13d0141012e230825300a20a1c05683f501da03c422f810900d20c3433884a3047a2114025410988be0a84028c0ad07ea094c0cf8131044609640be818105c2117c35b810900a2268c03a89c28213117c034867102fa03c40848fff063e0afa028c0ad0d6e01ec87980510842096408e818503ca138c3fc87ff2412208c4f588cd00ea2a920c2c6b7298e30bc2b286a51555047603d90f3015a10849e894c7023a18da0c0c051015a0fd41ec807b01ca06d40dd88730d4a23240c280a10e4e1e3c1a4834b062e125c5b48887263505f605683f5033e01ec12c800703221adc16081090ef20d140c6860d175e0b145594131815a0fd411e410980f609640ea8109179a2edc5d68b710aca0b5a084c259289a2ebc55986ad174902f62b2812d24f202f2047c11d0cb501de5758a9715a6505c572405180a20b8412c80770d9e3cf203bc05100ee08647e14077843e0146028864b00f609642528259015a0144325857707ea0fbc853831508be29340474051815a04c4210901f29ea117c1fa83ef07b20394084802f02fa3f0c7d38fbf1f36279c03e8051013a06147bf40518a7601441d8807b01ca1c84391870f0e221c7c9d7856900ee16aca1a92e3182505f605683ef0262) (ReplayFast.packedGroup 6 0xd8c3ca92090026108c53485db04aa291492581f72add016601f801300d60164325883d011210a4211808d144a299c53481d31a16176c04280fa811b01ac0098423085217c4325883d03ae342c00985db04aa01bc5708085154d019621180c500c9022603584be810b1e54904879d0f96492c9868217076a0e44853407d813201960378ae080b300fc035805914e6120c537405980a200fc02c405b8bb6004a02cc483154501460359240807f4f4401f94d3107900fe01f80510e0a18fc9e882e101fa02143da405180d6014497a8a9280a329d40378aea807f20f49e8403d8852004a013c027087500ee0e689a503ba0d0c1f292e8807300e40378ae6807301ac5384037a536353443e402f811a4c1c3718766801f003c71d81691eed003e7bb846100723dfc1f78f750afa01f41b58f7b07b200bc04b8493033e23cc22980371ef21c8439a80f906b2027408f87c100e20194473800e807311847bf80971ef6067c47981ce806f15f43d7835908a63de2005d0d70016124c02d8037216a00e486e8fff00764094a92811905b61e9c409824900a24c9c1b7403b8016124c01c90dd006e42d4202805a8017437401c8037216a0fac01d8525012e25dc74387ad0e7a1cac05191a1001601bc08f40378072432c01e83d907de435c8618461092600dc22990d2807b11842498039012e437486b8977033e073a01cce6f0072432c86e8169011100e601f887520da432c01c83f11efa01440478493007a43740b4866b216a08ec1c0902504d633ac22a91f1050e22a47ff93730be6193a01fc87520da432c01c83f100a2023c24990df00b200fa047c15d084d00e68658039007f05a485a4039847600fc24990d706ee21d483690dd072200e47ff8c9f08ba1d9201fd0d7204a43741c890c31b4200fc1c087a30f4e1ebc40993a71aa61234245918d010614942be92851aea223441c85ab0d3a033c3df8199104e20743e592090f064b54123936f0bce03a2044d0b507ce435a033c3d70989018ea3e811880b7118c86f4059a7863df2028c027219500e686e90c321ae437c34f80390b461e9a01cc5fd1ef900c613d83808043107c8f640198866004e00080bd00423eb40338021229e014402c823b007200c4009825900b6006403180731111018e000837701120bba02dc02121920004020803104b2170435082ab114a017c1ec83dd0afe109c81a405184aa019c000837700a2433202cc23b04aa019c000837700b2018c78c915501c6016a031c00100ce1b5c11d805929720ddc031809109260bbc02d8089926a1c92031c0670042453a02cc0670dae0004a5c8039002609642e08fb31f623ddc04786a10032535201cc0211f5a00e411d805905de404c14380670002170402080c3131215fc04440598072019c009854904aa08147f892c1126a0a1c0008377242e00c412c85c119f20f6403182b100b207bc276881710321eac3af8e07016d018e11d80670042277a018c013000e00848a7802100c600c4864406380424532018c00100621b5c03194b90123170406b406380423eb2018c03900260214010815d2125008600080910062019c02e802100c6004c2ec85d300ce01042e08ceb0b5e0a5406c90128123019c0108063123a33aa033c007002500c601880210082018c2e084931e321a942d740318042018c0098115006233aa010c03904763ec47a3857f0041018e00083e71f6200041f390cd06ee004c12a800700a3455415580e3257900867d880130b8200d401080a08027004c7d790cb00a20aac154915308c63c5a028c01322a2000402890390b823ebc02080d5128901660f380590d4207ba02ec0630241004e10e801280a308ec01cc0bd0001004e03380390aae039402e8f7700263acc0bf80011ad208b41d994df042e01447d987ad1e6a247c0378415137e03ac7d5401380ce024400980e500ba17041d983790f4e204c35c84ec81d70bcc1b2406780ce00042ab940880cf00040338a0b01ca08ec7a3857f0b8203aa033c06701ca08ec7a3857f0b8205e401a80eb87261672072c21d1f61038e840929b202502f61bb918b06ee09641ff85f081674af40bc405d8a42017201cc03901663a5201cce41017a0004720837700721d743d5918b0bf900e60008e410a5a0ddc01c81f481af4714044875b09ea272a05ec2ab1cd502ce72080071271026604c9330816329d452c8785147902bea1f83b321cd02b60cb8263036e0aa41498f4e8143001c7d940898d42017a035c06b0aae0224129802700020ddc8c583ff017901ae01380a102f201ac1d9808904b2039410e8e411f624afc028817313260ffc06b406b804e02843b6817901123a447d78d9f2022247ca8e8dc906f24b743d682870ebe432c186876300d50286013804a8113009c12980892536404412980892536009c12c85770ce6526a044c0ad004e3ec412980b30142155c9cd8179261e0e4c04440a184b202bc0598027015a3ddc7d788ff01ae3ec405880a081af0ccc4c189030c3a22c2058c027072502b6059802704b2000410e837704a602b4a8e80b11aca454404480d587ce452a058c02704b202b4a8e825300020ddc10e8219016615dc0588673206102c612c8577004e02243398570815b083c10c901103223faa050c04502f102467208fb107da3eb2047cf771f623d1c7d9807b8d42))) (q (q (ReplayFast.packedGroup 6 0xee449a806300ca176c2c1406380c60a9c03e806306a601941cc846108be0b0415086b7096606d2031c06500fa0ee449a80e523da0514031814900061df4057895904f90526032807d07320ee449a825502ee000c1dc8491013e078c42b803709090516032803b00fa0e640018145125600ec5ee414581622f9417587cc81cb01f41dc893500061c142ee8dc9107a3974046407d81ca095403285b90ece01f402940e580ca016c07283990635048e03a80b681cb004c032805b0732102c1708003062600ec4ac80b127a201cc072407b80062792032c59f00a5017e468831480b3000ca414053847a000e02d8002808b01d403980c2805b05740f681d48007014c02c81b3035e004c0168003090a011403d819900320c4c18a819d0c924ffc0ae805f0bba0e7c20d827308ea09dc0d0405980f6004c0168003090a0c4c18a8053003201640c58255006e052202cc00300a60114009802d00f6016418a93ff0626006401d805f024602bc49a94ac80bf12149fc941d08160e740a24053808a004c016800300f60c54189803b090a016420f80bb029a020403986130fc206a4a7a80ae8007095403d8013005a10a418a828702d6011402c8003025a057411d80652a6e0e6402f8053029901960a980ae80bf407ca7a874c80a7014c27383990e121704352805f08fa28ea02fc6bb035615fc02f4003802610a403d802d062a0c4c273816b029a0e6402280590476062c040823504ea219403286bb0e9a06ac0578003030604f4323418ba77e06820b5c07b005a00ec189414d836203a610e800a80f70734022807b107a01ec02d83b9126a035e10c86ba80f701141dc807b0ea2035c1ec816b0895035e022823b01ae0ee449a85c101d205343e3868509da205c40c87ab0ebe16cc83f866f1ec50536231807a81d341f47b687c5114a08748558007214d035e2e0906520de408c01a8897128101ee02283b9126a08ec03d800710e6035c02283b9126a08ec03d800702ee016407640d7808a0ee449a823b00f6001c0bb80d7031602ec046844b029a06d403784b101d1062e11d8045077224d403d800702ee06dc04881830369035e51c80bb000a112c0a6883315a501ee02985c10542079406b8f6f1eca3d8c7a0807b1ec1035e2e0818b20fe035c832418ba57a016c0c541e5a0fa3db43e292bc808b01141fa801283c73a4c15641e1810a1dbc1f1908c829b0e640a641dd8242092405d823c83b708748034057872209a402b83e3227d076620f801283af1754009410982122acc0388ba483ab0e5c0c441b18e36003a018c3e70061012605a804882af06c40ab415b8686056a0e9c287139d074612f88ae81630c1c05841bd87e206f20e7c6a112d107360168012838f17741db41c380e603c20dfc5ff013106ee0ce81be837307f4090400f801e3dc2076caeb00de03b2089c5ab292501b6126812080a700d4019805280d701ac036408f80d6023a00fc01f0225032603580c880ab01ac02a41a580d60692066c06b019906a603582e28343007c4d4419d80d609920cdc06b120106660358970832f007c3e4418d80d628da0c4c01f080d061603581d08303007c497417d803e217a0bcc06b049d05ce03586a8810301ac040416f80d624ca0b5c06b084d058e03589c482ab007c4274145803e1bf209ec06b259d04de0358a54826301ac528412d80d633e2093c06b1a850486035825a823f01ac21c411d80d6078a08dc06b1461045e035886c821f01ac434410980d6291a081c06b149503ee0358a1c81ef01ac51040f580d628a2078c06b146903be0358a5c81db01ac53a40eb80d62892074c06b14dd03960358a7a81c701ac53c40d980d6286a06ac06b145d03460358a2a818b01ac50f40c380d628ca05ec06b143102de0358a22816301ac52f40a380d629fa050c06b14590276005821d001d026679780071fea0512042c76f07da2242020c103027d00c6020869f006101f62c788c280db092412d405980da00ac35b800700da096402c8cf926561a240c491f10d161adc12a937f077224d4101803b02ee046435d874d01a20cca036c0850d6d016635b80850c4e09541ec87012656062498c868b1a52001c01080590132253c05c80ab08c60ee4a7a85c100da082c01d86bb0e9a06ac0b5807c80db228405682e700d9026600f83f5069d0216313800700b20c5203ec0331289019616990510762413202cc02d0c36218ca74403b80d600ec52e803f80de2b4a01dc06b007e12fc03580651202016417080130852108c01d8085011a01f4397879b06b6342c1a2830b00a101f6035807d1525021601d8013084610a403580651202016417080850c7e0c2c048809906b61e74398807d0be102660e38278812301ac549408580b2534418a403b8026108c214806b00ca240402c82e1147a299c534803b010a29cc685879d0f964c0453691f901f5021651282e10c7e0c2c524833f06b61e743a485d505fa0e2c3448a5914da12b419c403b8852299c5128a3d0e120b0c53a90e3096e1e7401d874914da021431f830b14920ce452c85d523b902165368a3d14ea438c3cc87dd144a0c54539828708fa29ac9b0843d04e24dcc0584065807e022402c82e1010a120c18a80510dee019450b80972905019604280650025023603585f0810b0164035802514ea1bc41708a2503a6) (ReplayFast.packedGroup 6 0x497c16b879d0f2a16542cb85930f9648243c18005094203d40678245261a088c04193c7179203dc33c816d0bce056203ec02100f603c403c80d900c202f48f587ff10462334075407980f203c403dc01301aa1a2403080bd0fd2030c05b820129a2015203cc0791c4603da03cc0eb00c202f403c84b70042165c19e8f85109a208ca53802080f301e406a800501d6120c03c80d5094203d403080bd0042030c08988290f3e438c05b407980c202f497a80b680c301e405b818500f60184078407b81d601e406a80210a2e534c3cb80c280c301e406a80610346015203cc01301e2018402a8021016e0d0424180c3026e180c9e78799106e2804075406191d2018403bd4d101e10186002807901aa12c40108597016e01dc03087fb10360bb407b81330c460afc13a8187018901e600980f10906018601080050b2e030c376813300f201dc5eb806080f304cc01080050b2e0a1c05b86ed03be54dc23e93030142034407b84ab0c620cdc1768f7b092601e442580f904fe211c41b865080c300842cb80b701aa061403b84b100c2201437783370f3e17fc07b82bf04ea04c48f2407980421bb408080b680ef008406a81850c2101be1f592dc80db2d3c5a38a07152d007e22a801e809705a4025406b94c60a6481f400380060772032c00300d9018e00181b880bf000c0354039800600e202dc00303490166001814080af000c62d405380061d0a026c0030ab5011600188f8807b000c07f403780060642014c003165d009e0018576804b000c09040238006047a010c003023500660018026802f49d41fe4015a9a2006405c80970026010c05a8017002a1adc3128022802f534c35b94d1000e115418a885726e606dc32f80ad031a005c01040238006009c003804d06ca514414e82c92021008600190f302122424073879d111e2c748fe81028033534ca6883150056004c35b800729a208ec00c801b0046021c04580ab072e17e4946846b015a089c0da40198056004c35b94d10476534c00c8463003a04344c3953b13fe0474085401d815a015200cc1bf0d6d005e0c1887280271adc003932f0d0e189498994d1004a1c0ca698497062a215c7978873040e169a008c1df2605002614881a68007016c00c802110a600a401b84610022117c15e845300b2002412a801307de177401082870032005c001811d003a0a1419a817303f2049201bc01100b2008401483b9006e3a4c0bb801129a2006400b807700de033201bc0210032214a010c029004200dc9cc80111f3a052c00c8017000624d4a68948310e250740408177082e037a01bc019002e1212010c0370042016400840218052005c00c8045007a008416e80788043002420f9225004101161098935003220f400b80af08a646dc242403d894e0c2454d403b807a407a014c01900520c4a01bd4d1002100a601480110012000c01b827500760e0c1c280530b0a0fea01dc009000623941fc40378032005c2428f5b126a005c00c8485029600a4004800310e20ffa014c017002200640018255047a1214324814b290600dc0e38851023a1634491401d80ea01cc02280d5299a02da008c011003a006400b874e803b004400c80170012004c20f94f5130e0024009841f29ea004401d85d50bba016c35b801d05920b540e3805f0052015a02fc3670006057c14d401d8d6e0024009841f29ea004401d805b0032005c00e916f059e0b44a0f8056803b0024009841f000600a400e83fc80af00241ec80030b820a0c4af81190d761d3405786e5238900a600b80130012107c0e0801902c2016c0848029060a0274a668778805300240018a4d033d00760018255117e08f2008c0130bb6007412a80290e02000c43582030d16004200ec019061e095400e8029040a01d40398507112a02fc07d402980320c3c797401d84aa006418780171e5e07dc1028507112a02fc4d84019800608f400e805b0e0a000c01482490032124404f4019803a000c031802900b6017c00c94f500ae1d3202fc01d0006053a02bc01d00b6053400c802929ea000c02b86a10d4a26440cf8465065d015ea698075038500a600e94d300b6075c38280031e5e019402f830d0da6015c014406580b20072031c03b29060c3200ec2550032007402d81d72a321c140018063013e198c0ab823d02f20c9c0dd406380c6007402d81d72a32006430d866b08be01941a2887280cb53d406b806480c7018c00e805b0e0a188c0884065a9ea005c039887302ee058c0e089e90b9e06a2031c01d00b6075ca8c866306160674382800304aa08f41938788803b534c02d870503ae3cbc3b386630032002423f8063061a207c00e818107064d6a031c05b02e200bc80f8287295a192c00483d90b821aca02bc9270b1a46c412a826c803b0e94404801d09aa0c8c029403d8d4200be4b3821d03d100660ec8008802f00f4004c063000602345ca845f002e1184004808d00b61ce403d4009811a120c00b866300b6004c0e3866b00c6000c017809b0baa0064031800308c2015c00482bf083608f406d8323260d00be00b86630026071c2ea80190cd6018c001830d00aa032423080570012128c20d82cb047a06cc191802e802f023403180170006078404290a280af018c004916b0031005e0318003002e087c2fb8092802f004c00b80630006087c02b406380fa)) (q (ReplayFast.packedGroup 6 0x2601f82e100420244076941708620222003c0010072002c11040018002001c10e82870075001e00480010046001c03b400980aa002400a800108ca010200ac00100460072004c001004601da000c00900aa00543358673000200bc80f94ad002e08ec0258f4d0062017200bc673004200a2000c0230cd60afca69830b0002021403281290086023c09e8767025a115c0be8de72442082200ac0090042005400b823b0096011200bc021047a00a400b8007254200cc3e381f50eb6462c40692dd009a25e2014c04708be01540118164802b009c004805500be08f40258023002a057402482bf01520574011803d02aa007a00ac0e90012015402f823d00960b8401180150c4e00fc189819b00c600ac014862901c10116022800700464af44bc897f00b625a434a8616808b4af402e4015800204b4010823b00aa008c15f80430182005495e80450ee1013602f802312fe016c0bd8968808f407c71a806f00b900f6a55802480130a1c004403b80760152004c0230012001c01e400980a20152000c3d90046000400e8077000e1194029828719d6024a000c0090176025c1ec802305c2011c143800129a6066c01f804b004200e496e80ed28d61e743a4804f000e0afc08a804d216e02441be818e809f00fc074804d86860242000c009008e0f64143802125ba009c07480bb00460094189800100ba07ec52b801504b900061fa8000808f013402c40098046002402380770c02013a023c0550012087401dc0050075006e17b803e80130f6411e802100120a1c02f92dd0036011ca6980ed12f2017402d8007039d011e14392dd00be009c02e401b847a017c01080170036534c016d56f01d9006e00b823d0012017c0108023004a08c4119803f01d238d41898f5b005a17fc15b85330036065c0bf808700d900b600b8023057e003402380ed248a0622004c02300aa00b40038009010a083c097402d804a0374016405980aa009c028c00500460874454404d80aa008c335803d800a128a01dc023014e001c01e402d800a015401188a9042e008c01682a9018d00b6011802c8013008c15580088047008c22f803b000a008c00b803b00aa0544074403b8046012c01d82b10566008c00b8085005e006c80f8e3500fa52b201dc02308c21afc011402b80b20d8a011c03b004e00ac01d8051009a00ec015802280a300ac01d80550ce605d41558098809b2434026402b807600ac1438707004202ca015c02b0076001c01394d300422f7434280ec805709d401d8287004a009ca69802b0432008404089c88057009c31f81c5058e00ac11e403b80a200ec02a8025061a0b247ff82a9116a006c08382b5027e0a7a01dc05100760c4c15882b3004a1e9471180688077014414382c900760172028c041000a0142030c62704b9017610781da8037087400d405b841e4022029c00500c2001c0284023800e008a028c055054606dc1548872809f001c020c093050e00ea01ec28b11b900b601684928077008495e402d852e3f5a015c2490269008e002806080373ae41078ec4802f00dc230800700c1003601d8ffe8017158c02840058016118400b800500f2006405d80230822010c08e853e800b0034027800d08c201542318005008605bc05581f3052900161ff918b0d6e0174051800500e203b2006c46100160154329800d23160014231932100ba03b403880a2801b010c0c9819502ba02a400681f32081005e230800b00561394273802d08fa006c05d8a4d002e019c4da401b88fa115c015802d09ca004c005846100aa016c3c5896b007a006c069802100f601d201ec12b1482068404a88ea805b00b4009800b0906118402a811508fa013c1d2841d08162e5400280f30106008401c89110fce31043a98c388057004c2308055022a00f401683ff231602c4002841300a606b4015402d8086002c241846300aa11f402781d3256e0ea4188854f005900f60058461007a01fc8c5403d88c2194c0ef84e90dd2120c08a80b1000a0c041ab813b005711f461c807101c5002e23186b7004a00ac005850f023a00dc230846300aa2604076956f04960104042402b804a002c01e802b0086037201ec0250016118c01580430d6e032c46b402b88c6074c02a400b88c20154231802b006e05744c086b700f6002c10e8085293900ae231805500e6009c01e8025005601ac0838d8f25a208bc09a8261047900ae01580ed01fa1a12039c46300aa27bc07e807280f703b41a0803e80eb24ec04640738d6e1a140bb80ec80d701ec1d7807305d201aa039ca771eca0a3c7aa402180e601d40104093843224da014c03f005201149c18b3081170c5404281290e71021e0a181470342378201fc087007e03ba043c0730245021606e80248107072c0e4802080fb0fb41e6407b91da041449440798046059c00c4077857645bc02a401d85720072030c2a105820152010c0b700f6018405e807729a203c41a1802124aa0352010c483004101de01080770906035203bc061017a02dc02a833f00f64952010c021016e1bec03d8061017a01e405080c300ee015409b833f2792056c07880132546035203bc077018602dc0308079014202f40ad90e280f701e40508061017a12a425780d5002603c203cc02100f603c4376807901b216b42438061017a043c08b807d01aa02dc0cd834321c6) (ReplayFast.packedGroup 4 0x28003000e00840068000800f000c002803f00360084a698009068203b2001c0050006008441e80018072009c00580008007120ca69802101da00e401f80050112003c00380090b2e1a841a1808d0132000c048400fa9a603b4007803f06064bd454b4005806e0012007c28900a9003614382fe800300047b5400980023d82003c0011ed90016003800d0012003c14380050002067c4db804b002d003e00081df002606c41438005033e00443a2804b28161aec4db81bd014a23f2004c015001a001c241800f00123ffc0018018801f534c03d400d8042000400a94d3000e0a1c01c834501da003c7bf8597006a00247ff80850476009404683f1047e003200bc019281500563688006801b00047bf8f430ace3dd2004c0011eed001e0048007004a0154010800d002e520a006c0130059002600380090cd6534c006802101d9002602a80071ffe009401083130012018435b8080801309d4117813903a1001e000802500aa0b8406e804b000e000c004830b29a63a4c35d803901da10c400c87cd0b2e3ec2004c055002a001e0fb803f05c2049c003830b29a60022003c021000e015c1b94017847602ec12884332021005601280dd016a02a40ae8313007a022c0aa82c9003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28069 : (runProg 6 (evenMask 217) (s28069,get4 s28069 0) p28069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h40 h76 h82 h84 h86 h88 h94 h96 h100 h106 h108 h110 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R (R Z7351 u94 94) u118 118),(R u1 Z3 1)⟩,⟨Z963,Z4706,Z963,Z963⟩,⟨Z1977,Z5679,Z1977,Z1977⟩,⟨Z2966,(R Z6651 u40 40),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z212 1),(R Z4008 u96 96),(R Z7653 u40 40),(R u1 Z212 1)⟩,⟨Z1285,Z4877,Z1285,Z1285⟩,⟨(R u108 Z2274 108),Z5831,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3138 63),(R Z7002 u40 40),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4176,Z7756,(R u1 Z426 1)⟩,⟨Z1410,(R Z5046 u76 76),Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R Z6182 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7135 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,(R Z4474 u100 100),Z689,Z689⟩,⟨(R Z1737 u42 42),(R Z5463 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2712 49),Z6460,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3579,(R (R Z7247 u82 82) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,Z7396,(R u65 Z27 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4739 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2060,(R Z5723 u96 96),Z2060,Z2060⟩,⟨Z3006,(R Z6703 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z271 u22 22),(R Z4050 u76 76),(R Z7682 u110 110),(R Z271 u22 22)⟩,⟨Z1301,(R Z4919 u76 76),Z1301,Z1301⟩,⟨(R Z2345 u110 110),Z6031,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3195,Z7035,Z3195,Z3195⟩⟩,⟨⟨(R Z482 u42 42),Z4338,(R Z7791 u110 110),(R Z482 u42 42)⟩,⟨Z1490,Z5113,Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R (R Z6208 u40 40) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z7167 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4520 u96 96),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1810,Z5530,Z1810,Z1810⟩,⟨(R Z2778 u22 22),(R Z6521 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,(R Z7266 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7571 u40 40),(R u1 Z45 1)⟩,⟨Z1142,Z4764,Z1142,Z1142⟩,⟨(R Z2104 u42 42),(R Z5759 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),(R (R Z6910 u40 40) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4092 u76 76),(R (R Z7708 u94 94) u110 110),(R u15 Z305 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4981 u76 76) u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2373 u42 42),(R Z6103 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3238 63),Z7056,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4388,Z7816,(R u15 Z531 15)⟩,⟨Z1513,(R Z5147 u96 96),Z1513,Z1513⟩,⟨Z2619,Z6242,Z2619,Z2619⟩,⟨Z3434,(R Z7190 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R Z4568 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,Z5557,Z1893,Z1893⟩,⟨Z2859,Z6560,Z2859,Z2859⟩,⟨Z3670,(R (R Z7289 u82 82) u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3930 u96 96),Z7631,(R u65 Z130 65)⟩,⟨Z1239,(R Z4855 u96 96),Z1239,Z1239⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5790,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3106,Z6979,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z346 79),Z4144,Z7733,(R u79 Z346 79)⟩,⟨Z1394,(R (R Z5013 u76 76) u100 100),Z1394,Z1394⟩,⟨(R Z2478 u40 40),(R Z6143 u40 40),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7114 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4430 u100 100),(R (R Z7849 u110 110) u118 118),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5183,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,(R Z6287 u118 118),Z2664,Z2664⟩,⟨Z3512,(R (R Z7227 u82 82) u94 94),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z793 79),Z4628,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,(R Z5606 u96 96),Z1932,Z1932⟩,⟨Z2912,Z6608,Z2912,Z2912⟩,⟨Z3724,(R Z7330 u118 118),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R Z7360 u118 118),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z4716,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2002 u40 40),Z5707,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2988 u42 42),Z6663,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4016,Z7659,(R u65 Z226 65)⟩,⟨Z1289,Z4897,Z1289,Z1289⟩,⟨Z2300,Z5854,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7013,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R Z7766 u118 118),(R u65 Z441 65)⟩,⟨(R u20 Z1414 20),(R Z5053 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2532 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7145 u40 40),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z693,Z4494,Z693,Z693⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z6480 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z7253 u82 82) u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,Z7444,(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),(R Z4743 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2070,(R Z5742 u96 96),Z2070,Z2070⟩,⟨(R u106 Z3011 106),Z6708,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4068 u76 76),Z7686,(R u86 Z281 86)⟩,⟨Z1305,(R Z4957 u76 76),Z1305,Z1305⟩,⟨Z2352,Z6040,Z2352,Z2352⟩,⟨Z3199,(R Z7041 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z491,Z4350,Z7795,Z491⟩,⟨(R Z1494 u94 94),(R Z5128 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R Z7172 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z732 15),(R Z4534 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5534 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2811 63),(R (R Z6528 u94 94) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3637,(R Z7271 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3875,(R Z7585 u94 94),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1156 88),(R Z4816 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),(R Z5764 u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4108 u76 76),(R (R (R Z7714 u40 40) u94 94) u110 110),(R u15 Z315 15)⟩,⟨Z1369,(R Z4990 u76 76),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6108,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4404,(R Z7822 u40 40),(R u79 Z556 79)⟩,⟨(R Z1525 u22 22),(R Z5152 u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2624 113),Z6254,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z7196 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4584 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1899,Z5579,Z1899,Z1899⟩,⟨(R (R Z2882 u24 24) u40 40),Z6572,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3684,(R Z7296 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z149 4) 20),(R Z3973 u76 76),(R (R Z7636 u40 40) u94 94),(R u20 (R u4 Z149 4) 20)⟩,⟨Z1248,(R Z4860 u100 100),Z1248,Z1248⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨Z3112,(R Z6984 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u4 Z364 4),(R Z4150 u100 100),(R Z7739 u118 118),(R u4 Z364 4)⟩,⟨Z1398,(R (R Z5019 u76 76) u100 100),Z1398,Z1398⟩,⟨(R Z2504 u110 110),(R Z6155 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3264,(R Z7119 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,(R Z6336 u110 110),Z2668,Z2668⟩,⟨Z3524,(R (R Z7234 u82 82) u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4646,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,Z5623,Z1942,Z1942⟩,⟨(R u49 Z2929 49),Z6620,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3739,Z7335,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7380 u40 40),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),Z4726,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2010,(R (R Z5712 u96 96) u100 100),Z2010,Z2010⟩,⟨Z2992,Z6672,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),Z4030,(R Z7667 u40 40),(R u65 Z238 65)⟩,⟨Z1293,(R Z4908 u76 76),Z1293,Z1293⟩,⟨Z2313,Z5868,Z2313,Z2313⟩,⟨(R u127 Z3164 127),(R Z7019 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4320,Z7773,(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5091 u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),(R Z6198 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z7151,Z3320,Z3320⟩⟩,⟨⟨Z697,Z4502,Z697,Z697⟩,⟨Z1785,(R Z5510 u96 96),Z1785,Z1785⟩,⟨(R Z2750 u118 118),(R Z6488 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3604,(R Z7257 u82 82),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3849,(R Z7454 u40 40),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1052 86),(R Z4748 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2077 u100 100),(R Z5750 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z3024 63),(R Z6894 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z288,(R (R Z4078 u76 76) u96 96),(R (R Z7690 u40 40) u94 94),Z288⟩,⟨Z1317,(R Z4967 u76 76),Z1317,Z1317⟩,⟨Z2362,(R Z6075 u40 40),Z2362,Z2362⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7045 u82 82),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u106 Z503 106),Z4362,(R (R Z7801 u40 40) u118 118),(R u106 Z503 106)⟩,⟨Z1499,Z5136,Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R Z6223 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R (R Z7177 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R Z4542 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1828 4),(R Z5540 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u63 Z2824 63),Z6539,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3644,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,Z7594,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R Z4827 u96 96),Z1181,Z1181⟩,⟨Z2135,(R Z5779 u100 100),Z2135,Z2135⟩,⟨(R Z3092 u44 44),Z6929,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4120 u76 76),(R (R Z7719 u94 94) u110 110),(R u79 Z328 79)⟩,⟨Z1376,(R Z5001 u76 76),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6125 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7103 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u4 Z576 4),Z4414,(R (R Z7830 u40 40) u118 118),(R u4 Z576 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5156 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6268 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R (R Z7216 u82 82) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z763 15),Z4600,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1919,Z5583,Z1919,Z1919⟩,⟨Z2891,(R Z6587 u110 110),Z2891,Z2891⟩,⟨Z3699,(R Z7303 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3978,(R Z7642 u94 94),(R u4 Z159 4)⟩,⟨Z1259,(R Z4865 u100 100),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z5813,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3116 108),(R (R Z6990 u94 94) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u88 Z399 88),Z4158,Z7745,(R u88 Z399 88)⟩,⟨(R u20 Z1402 20),(R Z5024 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2514 49),Z6160,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R Z7124 u94 94) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4456,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5427,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),Z6412,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3543,(R (R Z7238 u82 82) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4680,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1954,(R Z5660 u96 96),Z1954,Z1954⟩,⟨(R u113 Z2943 113),(R Z6631 u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3746,Z7340,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R Z7392 u110 110),(R u65 Z23 65)⟩,⟨(R u20 (R u4 Z984 4) 20),(R Z4733 u76 76),(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨Z2028,(R (R Z5716 u96 96) u100 100),Z2028,Z2028⟩,⟨Z3002,(R (R Z6695 u110 110) u118 118),Z3002,Z3002⟩⟩,⟨⟨Z262,Z4040,(R Z7672 u40 40),Z262⟩,⟨Z1297,(R Z4912 u76 76),Z1297,Z1297⟩,⟨Z2341,Z5882,Z2341,Z2341⟩,⟨Z3177,Z7024,Z3177,Z3177⟩⟩,⟨⟨Z470,(R Z4330 u100 100),(R Z7779 u40 40),Z470⟩,⟨Z1452,Z5106,Z1452,Z1452⟩,⟨Z2541,(R Z6203 u82 82),Z2541,Z2541⟩,⟨Z3325,(R (R Z7156 u40 40) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u110 110),Z4510,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1789,(R Z5521 u96 96),Z1789,Z1789⟩,⟨Z2774,(R Z6500 u94 94),Z2774,Z2774⟩,⟨Z3616,(R Z7262 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7471 u40 40),(R u1 Z41 1)⟩,⟨Z1075,Z4756,Z1075,Z1075⟩,⟨(R Z2081 u100 100),(R Z5755 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3045 127),(R Z6905 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4085 u76 76),(R Z7696 u94 94),(R u86 Z292 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4975 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2369 u42 42),Z6090,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z7050 u82 82),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4374,Z7807,(R u15 Z518 15)⟩,⟨Z1506,(R Z5143 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2596 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R (R Z7184 u82 82) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),(R Z4550 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1879,(R Z5549 u100 100),Z1879,Z1879⟩,⟨(R u127 Z2840 127),(R Z6555 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R (R Z7281 u82 82) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7609,(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4839 u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2170 106),(R Z5785 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3096 u44 44),Z6972,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4136,(R (R (R Z7728 u94 94) u110 110) u118 118),(R u79 Z340 79)⟩,⟨Z1389,(R (R Z5009 u76 76) u96 96),Z1389,Z1389⟩,⟨Z2470,Z6135,Z2470,Z2470⟩,⟨(R u127 Z3256 127),(R Z7107 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4420,(R (R Z7838 u110 110) u118 118),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5161,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,(R Z6278 u110 110),Z2652,Z2652⟩,⟨Z3491,(R (R Z7220 u40 40) u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z767 15),Z4612,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1924,(R Z5588 u100 100),Z1924,Z1924⟩,⟨(R u88 Z2903 88),(R Z6595 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3706,Z7322,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,Z3996,(R Z7648 u110 110),Z194⟩,⟨Z1268,Z4870,Z1268,Z1268⟩,⟨(R u108 Z2224 108),Z5824,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),(R Z6997 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4169,(R (R Z7750 u40 40) u110 110),(R u1 Z415 1)⟩,⟨Z1406,(R Z5028 u76 76),Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z6170 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7129,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z683,Z4466,Z683,Z683⟩,⟨(R Z1733 u42 42),(R Z5443 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6448,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3560,(R (R Z7242 u82 82) u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u20 Z922 20),Z4692,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1973 u118 118),(R Z5668 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2955 113),(R Z6642 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,(R Z7345 u94 94),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7352 u94 94),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z4708,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1989,Z5683,Z1989,Z1989⟩,⟨Z2978,(R Z6652 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z213 1),(R Z4010 u100 100),(R Z7656 u110 110),(R u1 Z213 1)⟩,⟨Z1286,Z4891,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5832,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3140 63),Z7006,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4180,Z7758,(R u65 Z434 65)⟩,⟨(R u20 Z1411 20),(R Z5047 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2529 113),(R Z6184 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z7137,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z690,(R Z4476 u100 100),Z690,Z690⟩,⟨(R u106 Z1755 106),(R Z5464 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2717 49),Z6464,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R Z7248 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7423 u94 94),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4740 u76 76) u96 96),Z1023,Z1023⟩,⟨Z2064,(R Z5724 u96 96),Z2064,Z2064⟩,⟨(R u106 Z3007 106),(R Z6704 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4052 u76 76),(R (R Z7683 u110 110) u118 118),(R Z272 u22 22)⟩,⟨Z1302,(R Z4920 u76 76),Z1302,Z1302⟩,⟨Z2347,(R Z6034 u82 82),Z2347,Z2347⟩,⟨Z3196,(R Z7036 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R Z483 u42 42),Z4340,(R (R Z7792 u110 110) u118 118),(R Z483 u42 42)⟩,⟨Z1491,Z5114,Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R Z6211 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,(R (R Z7168 u110 110) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z726 15),(R Z4522 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z5531,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2779 u22 22),(R Z6522 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3632,(R (R Z7268 u82 82) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7575,(R u65 Z66 65)⟩,⟨(R Z1151 u24 24),Z4767,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5760 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6911 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4098 u76 76),(R Z7709 u94 94),(R u15 Z308 15)⟩,⟨Z1341,(R Z4982 u76 76),Z1341,Z1341⟩,⟨(R Z2374 u42 42),(R Z6104 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3239 63),(R Z7064 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4392,(R Z7817 u118 118),(R u79 Z550 79)⟩,⟨Z1516,(R Z5148 u100 100),Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z6244,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R (R Z7191 u82 82) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),(R Z4572 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z5558,Z1894,Z1894⟩,⟨Z2860,(R Z6563 u118 118),Z2860,Z2860⟩,⟨Z3680,(R (R Z7290 u82 82) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3934 u100 100),(R Z7632 u118 118),(R Z139 u68 68)⟩,⟨Z1241,(R Z4857 u96 96),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5792,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3107 108),(R Z6980 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z349,(R Z4146 u96 96),(R Z7734 u40 40),Z349⟩,⟨Z1395,(R (R Z5016 u76 76) u100 100),Z1395,Z1395⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6144 u40 40),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),Z7115,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4432 u100 100),(R Z7850 u110 110),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5185,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2665 20),(R Z6288 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3517,(R Z7228 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4634,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1933,(R Z5607 u96 96),Z1933,Z1933⟩,⟨(R u49 Z2920 49),(R Z6615 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,Z7331,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,Z7361,(R u1 Z12 1)⟩,⟨Z969,Z4718,Z969,Z969⟩,⟨Z2004,(R (R Z5708 u96 96) u100 100),Z2004,Z2004⟩,⟨(R Z2989 u42 42),Z6664,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4018,(R Z7663 u110 110),(R u65 Z227 65)⟩,⟨Z1290,Z4900,Z1290,Z1290⟩,⟨Z2303,Z5856,Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R Z7014 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,Z7767,(R u65 Z446 65)⟩,⟨Z1424,(R Z5055 u76 76),Z1424,Z1424⟩,⟨(R u113 Z2533 113),(R Z6194 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u96 96),(R Z7148 u110 110),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z694,Z4496,Z694,Z694⟩,⟨Z1770,Z5487,Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6482,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3598,(R Z7254 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R Z7446 u40 40),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R Z4745 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2071,(R Z5746 u96 96),Z2071,Z2071⟩,⟨Z3013,(R Z6712 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u86 Z283 86),(R Z4070 u76 76),(R Z7687 u118 118),(R u86 Z283 86)⟩,⟨Z1306,(R Z4964 u76 76),Z1306,Z1306⟩,⟨Z2356,Z6063,Z2356,Z2356⟩,⟨Z3200,(R (R Z7042 u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z492 106),Z4354,(R Z7797 u40 40),(R u106 Z492 106)⟩,⟨(R Z1495 u94 94),Z5129,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2550 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7173 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R Z4536 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R Z5537 u96 96),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z6532 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R (R Z7272 u40 40) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7587 u94 94),Z88⟩,⟨(R u88 Z1161 88),Z4822,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),(R Z5774 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,(R Z6916 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z317 15),(R Z4112 u76 76),(R (R Z7715 u40 40) u94 94),(R u15 Z317 15)⟩,⟨Z1370,(R (R Z4991 u76 76) u96 96),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6119,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7096 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4408,(R (R Z7827 u40 40) u110 110),(R u79 Z557 79)⟩,⟨(R Z1526 u22 22),(R Z5153 u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2632 113),Z6255,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R (R Z7198 u82 82) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4586 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,Z5580,Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6575 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3686,Z7297,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3974 u76 76),(R (R Z7639 u94 94) u110 110),(R u4 Z150 4)⟩,⟨Z1251,(R Z4862 u100 100),Z1251,Z1251⟩,⟨Z2203,Z5807,Z2203,Z2203⟩,⟨(R u108 Z3113 108),(R (R Z6985 u40 40) u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4152 u100 100),Z7740,(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1399 20),(R (R Z5020 u76 76) u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2509 49),(R Z6156 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7120 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4450,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5191,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6338,Z2678,Z2678⟩,⟨Z3525,(R Z7235 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4648,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R (R Z5653 u96 96) u100 100),Z1943,Z1943⟩,⟨(R u49 Z2930 49),(R Z6623 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3741,(R Z7336 u40 40),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R (R Z7381 u40 40) u118 118),(R u65 Z20 65)⟩,⟨(R u20 (R u4 Z978 4) 20),Z4728,(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z2024,(R (R Z5713 u96 96) u100 100),Z2024,Z2024⟩,⟨(R u106 Z2994 106),(R Z6690 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R (R Z7669 u40 40) u110 110),(R u65 Z239 65)⟩,⟨Z1294,(R Z4909 u76 76),Z1294,Z1294⟩,⟨Z2318,Z5869,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z7020 u40 40) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,Z4322,(R Z7774 u118 118),Z455⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5103,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6199 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z7152 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z702,Z4504,Z702,Z702⟩,⟨Z1786,(R Z5511 u100 100),Z1786,Z1786⟩,⟨Z2755,Z6491,Z2755,Z2755⟩,⟨Z3613,(R (R Z7258 u40 40) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,Z7458,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1053 86),(R Z4749 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2078 u100 100),(R Z5751 u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z3025 63),Z6898,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4080 u76 76) u96 96),(R (R Z7693 u94 94) u110 110),(R u86 Z289 86)⟩,⟨Z1318,(R (R Z4968 u76 76) u96 96),Z1318,Z1318⟩,⟨Z2363,Z6079,Z2363,Z2363⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7046 u40 40) u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u106 Z504 106),Z4364,(R Z7802 u40 40),(R u106 Z504 106)⟩,⟨Z1501,Z5137,Z1501,Z1501⟩,⟨(R u113 Z2575 113),(R Z6224 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R Z7178 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),(R Z4544 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1834 4),(R Z5541 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u63 Z2826 63),Z6540,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,(R (R Z7277 u40 40) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,Z7596,(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4828 u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5782 u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3093,(R Z6935 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z331 79),Z4130,(R Z7720 u94 94),(R u79 Z331 79)⟩,⟨Z1381,(R (R (R Z5002 u76 76) u96 96) u100 100),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6128 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7104,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u4 Z579 4),Z4415,(R Z7831 u40 40),(R u4 Z579 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5157,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6270,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z7217 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),Z4604,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1920,Z5584,Z1920,Z1920⟩,⟨(R u88 Z2892 88),(R Z6588 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3701,Z7304,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3980,Z7643,(R u20 (R u4 Z160 4) 20)⟩,⟨Z1260,(R Z4866 u100 100),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z5814,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3117 108),Z6992,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z401 u68 68),Z4160,(R Z7746 u118 118),(R Z401 u68 68)⟩,⟨(R u20 Z1403 20),(R Z5025 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2515 49),(R Z6163 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7125 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5429,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6416,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3553,(R (R Z7239 u82 82) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4684,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R Z5661 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2947 113),(R Z6632 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3747,(R Z7341 u118 118),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R (R Z7393 u110 110) u118 118),(R u65 Z24 65)⟩,⟨(R u20 Z985 20),(R Z4736 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2029,(R Z5720 u96 96),Z2029,Z2029⟩,⟨(R u106 Z3003 106),(R (R Z6696 u110 110) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4044,(R Z7674 u110 110),(R Z268 u22 22)⟩,⟨Z1298,(R Z4916 u76 76),Z1298,Z1298⟩,⟨(R Z2342 u110 110),Z5890,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3185,(R Z7031 u110 110),Z3185,Z3185⟩⟩,⟨⟨Z471,(R Z4332 u100 100),(R (R Z7780 u40 40) u118 118),Z471⟩,⟨Z1465,Z5110,Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R Z6204 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z7157 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4514 u96 96) u100 100),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1791,(R Z5522 u100 100),Z1791,Z1791⟩,⟨(R Z2775 u22 22),(R (R Z6507 u40 40) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R (R Z7263 u82 82) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7567 u94 94),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4757 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2082 u100 100),(R Z5756 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 Z3049 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4086 u76 76),(R (R Z7698 u40 40) u94 94),(R u86 Z293 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4977 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2370 u42 42),Z6092,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4378 u96 96),(R Z7812 u110 110),(R u15 Z519 15)⟩,⟨Z1507,(R Z5144 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z6231 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z7185 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R Z4552 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1880,(R Z5550 u100 100),Z1880,Z1880⟩,⟨(R u127 Z2846 127),(R Z6556 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7282 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R Z7614 u40 40) u110 110),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4848,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2171 106),(R Z5786 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3097 u44 44),Z6974,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R (R Z7729 u94 94) u110 110),(R u79 Z341 79)⟩,⟨Z1390,(R (R Z5010 u76 76) u96 96),Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u44 44),Z6136,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z7108,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4422,(R Z7839 u110 110),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),Z5164,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2654 20),(R Z6280 u110 110),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3493,(R Z7224 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z768 15),Z4616,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1929,Z5589,Z1929,Z1929⟩,⟨(R u88 Z2904 88),Z6600,(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3716,Z7324,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4000,Z7649,(R u1 Z200 1)⟩,⟨Z1273,Z4872,Z1273,Z1273⟩,⟨Z2241,Z5825,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6998,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4170,(R Z7751 u40 40),(R u1 Z421 1)⟩,⟨Z1407,(R Z5030 u76 76),Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R Z6172 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R Z7130 u40 40),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z684,Z4468,Z684,Z684⟩,⟨(R Z1734 u42 42),(R Z5444 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2700,(R Z6452 u94 94),Z2700,Z2700⟩,⟨Z3572,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3572,Z3572⟩⟩,⟨⟨Z960,Z4694,Z960,Z960⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5669 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6644 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,(R (R Z7346 u40 40) u94 94),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7355 u40 40),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),Z4710,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R Z2986 u42 42),(R Z6659 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4012 u100 100),Z7657,(R u65 Z221 65)⟩,⟨Z1287,Z4893,Z1287,Z1287⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5833,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),(R Z7009 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4182,(R Z7763 u110 110),(R u65 Z437 65)⟩,⟨(R u20 Z1412 20),(R Z5050 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z7142,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z691,Z4478,Z691,Z691⟩,⟨(R u106 Z1756 106),(R Z5469 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),(R Z6468 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7249 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7441 u94 94),(R u65 Z29 65)⟩,⟨Z1037,(R (R Z4741 u76 76) u100 100),Z1037,Z1037⟩,⟨Z2065,(R Z5728 u96 96),Z2065,Z2065⟩,⟨(R u106 Z3008 106),Z6706,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4062 u76 76),(R Z7684 u110 110),(R Z273 u22 22)⟩,⟨Z1303,(R (R Z4955 u76 76) u96 96),Z1303,Z1303⟩,⟨Z2350,(R Z6035 u82 82),Z2350,Z2350⟩,⟨Z3197,(R Z7037 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z484 u42 42),Z4346,(R Z7793 u110 110),(R Z484 u42 42)⟩,⟨Z1492,(R Z5117 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6212 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7170 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),(R Z4524 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),(R (R Z5532 u96 96) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R Z6524 u94 94),Z2806,Z2806⟩,⟨Z3633,(R Z7269 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7577,(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z4803 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5762 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4100 u76 76),(R (R Z7710 u94 94) u118 118),(R u15 Z309 15)⟩,⟨Z1364,(R Z4983 u76 76),Z1364,Z1364⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨(R u63 Z3241 63),Z7065,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4400,(R (R Z7819 u40 40) u110 110),(R u79 Z551 79)⟩,⟨Z1519,(R Z5149 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6246,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R Z7194 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),(R Z4576 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z5564,Z1896,Z1896⟩,⟨Z2870,(R Z6564 u118 118),Z2870,Z2870⟩,⟨Z3682,(R Z7291 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3958,(R Z7633 u94 94),(R u4 Z146 4)⟩,⟨Z1242,(R Z4858 u96 96),Z1242,Z1242⟩,⟨(R u106 Z2182 106),Z5802,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3108,Z6981,Z3108,Z3108⟩⟩,⟨⟨Z353,(R Z4148 u96 96),Z7735,Z353⟩,⟨(R u20 Z1396 20),(R (R Z5017 u76 76) u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u108 Z2497 108),Z6147,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3262 127),(R Z7116 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4434,(R Z7852 u118 118),(R u79 Z648 79)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨(R u20 Z2666 20),Z6290,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3521,(R Z7229 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z811,Z4636,Z811,Z811⟩,⟨Z1934,(R Z5608 u100 100),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z6616 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R Z7332 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R Z7373 u110 110),(R u1 Z15 1)⟩,⟨(R u20 Z972 20),Z4720,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2006,(R (R Z5709 u96 96) u100 100),Z2006,Z2006⟩,⟨(R Z2990 u42 42),(R Z6667 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R Z7665 u118 118),(R u65 Z232 65)⟩,⟨Z1291,(R Z4906 u76 76),Z1291,Z1291⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z7015,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4314,(R Z7768 u118 118),(R u65 Z449 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5056 u76 76),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6195 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨Z1771,Z5505,Z1771,Z1771⟩,⟨(R u113 Z2744 113),Z6483,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3601,(R (R Z7255 u82 82) u118 118),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,Z7450,(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z4746 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2072,(R Z5747 u96 96),Z2072,Z2072⟩,⟨Z3018,(R Z6884 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z284,(R Z4072 u76 76),(R Z7688 u94 94),Z284⟩,⟨Z1307,(R Z4965 u76 76),Z1307,Z1307⟩,⟨Z2357,Z6064,Z2357,Z2357⟩,⟨Z3201,(R Z7043 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z495 106),Z4356,(R (R Z7799 u40 40) u110 110),(R u106 Z495 106)⟩,⟨(R Z1496 u94 94),Z5134,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2551 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7175 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z741 15),(R Z4538 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R Z5538 u96 96),Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,(R (R (R Z7274 u40 40) u82 82) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,Z7588,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u88 Z1162 88),Z4824,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),(R Z5776 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3073,Z6920,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z318 15),(R Z4114 u76 76),(R (R (R Z7716 u40 40) u94 94) u118 118),(R u15 Z318 15)⟩,⟨Z1371,(R Z4993 u76 76),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4412,(R (R (R Z7828 u40 40) u110 110) u118 118),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5154 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6256,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7199 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R Z4588 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5581,Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),Z6579,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3688,Z7299,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z153 4) 20),(R Z3975 u76 76),(R Z7640 u94 94),(R u20 (R u4 Z153 4) 20)⟩,⟨Z1254,(R Z4863 u100 100),Z1254,Z1254⟩,⟨Z2204,Z5810,Z2204,Z2204⟩,⟨(R u108 Z3114 108),(R (R Z6988 u94 94) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u88 Z389 88),Z4154,(R Z7741 u40 40),(R u88 Z389 88)⟩,⟨Z1400,(R Z5021 u76 76),Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z6158,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R (R Z7121 u40 40) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R Z6343 u118 118),Z2684,Z2684⟩,⟨Z3536,(R (R Z7236 u82 82) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4674,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R Z5654 u96 96),Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z6624 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3742,Z7337,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7382 u40 40),(R u65 Z21 65)⟩,⟨(R u20 Z979 20),Z4730,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2025,(R (R Z5714 u96 96) u100 100),Z2025,Z2025⟩,⟨Z2995,(R Z6691 u110 110),Z2995,Z2995⟩⟩,⟨⟨Z244,Z4034,(R Z7670 u40 40),Z244⟩,⟨Z1295,(R (R Z4910 u76 76) u96 96),Z1295,Z1295⟩,⟨Z2319,Z5871,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7021 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,(R Z4326 u96 96),(R Z7776 u40 40),Z459⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5104 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6200 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R Z7154 u40 40) u110 110),Z3323,Z3323⟩⟩,⟨⟨Z708,Z4506,Z708,Z708⟩,⟨Z1787,Z5519,Z1787,Z1787⟩,⟨Z2764,Z6492,Z2764,Z2764⟩,⟨Z3614,(R Z7259 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R Z7461 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1057 86),(R Z4750 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2079 u100 100),(R Z5752 u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z3036 63),(R Z6901 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4082 u76 76) u100 100),(R Z7694 u94 94),(R u86 Z290 86)⟩,⟨Z1324,(R (R Z4969 u76 76) u100 100),Z1324,Z1324⟩,⟨Z2364,(R Z6087 u110 110),Z2364,Z2364⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z7047 u82 82),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R Z506 u76 76),Z4366,(R Z7804 u110 110),(R Z506 u76 76)⟩,⟨Z1503,(R (R Z5138 u96 96) u100 100),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6226 u82 82) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3412,(R (R Z7181 u40 40) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),(R Z4546 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5542 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6543 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3649,(R (R Z7279 u82 82) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7602,(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4836,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5783 u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6960 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4132,(R Z7722 u94 94),(R u79 Z334 79)⟩,⟨Z1382,(R (R Z5003 u76 76) u96 96),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6131,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7105 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4416,(R (R Z7832 u40 40) u118 118),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5159,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6271,Z2645,Z2645⟩,⟨Z3467,(R Z7218 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),Z4606,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1922,Z5585,Z1922,Z1922⟩,⟨(R u88 Z2895 88),Z6590,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3703,(R Z7305 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3990,Z7644,(R u20 (R u4 Z161 4) 20)⟩,⟨Z1262,(R Z4867 u100 100),Z1262,Z1262⟩,⟨(R u108 Z2217 108),Z5815,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3119,Z6993,Z3119,Z3119⟩⟩,⟨⟨Z406,Z4166,Z7747,Z406⟩,⟨Z1404,(R Z5026 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z6164 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7127 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,Z4460,Z677,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5430,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6438,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3557,(R (R Z7240 u82 82) u94 94),Z3557,Z3557⟩⟩,⟨⟨(R Z889 u22 22),Z4688,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1963,(R Z5662 u96 96),Z1963,Z1963⟩,⟨(R u113 Z2952 113),(R (R Z6639 u40 40) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3749,Z7342,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7394 u110 110),(R u65 Z25 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z4737 u76 76),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z2058,(R Z5721 u96 96),Z2058,Z2058⟩,⟨Z3004,(R Z6700 u110 110),Z3004,Z3004⟩⟩,⟨⟨Z269,Z4046,Z7675,Z269⟩,⟨Z1299,(R Z4917 u76 76),Z1299,Z1299⟩,⟨(R Z2343 u110 110),Z5922,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3191,(R (R Z7032 u110 110) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z480,Z4334,(R Z7781 u40 40),Z480⟩,⟨Z1470,Z5111,Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R (R Z6206 u40 40) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7159 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4516 u96 96) u100 100),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1808,Z5523,Z1808,Z1808⟩,⟨(R Z2776 u22 22),(R (R Z6519 u94 94) u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3618,(R Z7264 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7568,(R u1 Z43 1)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R Z4758 u100 100),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2083,(R Z5757 u100 100),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6907 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z295,(R Z4087 u76 76),(R Z7702 u94 94),Z295⟩,⟨(R Z1337 u94 94),(R Z4978 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2371 u42 42),(R Z6095 u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3234 63),(R Z7052 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4380 u96 96),(R (R Z7813 u110 110) u118 118),(R u15 Z525 15)⟩,⟨Z1510,(R Z5145 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z6232 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7186 u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R Z4556 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z5554,Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z6558,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3666,(R (R Z7287 u82 82) u110 110),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R Z7615 u40 40),(R u65 Z128 65)⟩,⟨Z1235,(R (R Z4849 u96 96) u100 100),Z1235,Z1235⟩,⟨(R u106 Z2172 106),(R Z5787 u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3099,(R Z6975 u40 40),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R (R Z7730 u94 94) u118 118),(R u79 Z343 79)⟩,⟨Z1392,(R (R Z5011 u76 76) u96 96),Z1392,Z1392⟩,⟨(R (R Z2476 u40 40) u44 44),Z6139,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z7109,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4426 u96 96),(R Z7840 u118 118),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z5166,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,Z6284,Z2658,Z2658⟩,⟨Z3495,(R (R Z7225 u82 82) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z786 79),Z4618,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,(R (R Z5598 u96 96) u100 100),Z1930,Z1930⟩,⟨(R u88 Z2905 88),(R Z6604 u40 40),(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3719,(R Z7325 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4002,(R Z7650 u118 118),(R u1 Z201 1)⟩,⟨Z1282,Z4874,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5827,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6999 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4172,(R (R Z7752 u40 40) u118 118),(R u1 Z423 1)⟩,⟨(R u20 Z1408 20),(R Z5032 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2526 113),(R Z6174 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R Z7133 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z686,(R Z4470 u96 96),Z686,Z686⟩,⟨Z1735,(R (R Z5454 u96 96) u100 100),Z1735,Z1735⟩,⟨(R u49 Z2706 49),Z6455,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R (R Z7245 u82 82) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z961,Z4696,Z961,Z961⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5671 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u113 Z2958 113),(R (R Z6647 u40 40) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,(R (R Z7349 u94 94) u110 110),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7359,(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z4712,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2001 u40 40),Z5706,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2987,Z6662,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z225 65),Z4014,(R Z7658 u118 118),(R u65 Z225 65)⟩,⟨Z1288,Z4894,Z1288,Z1288⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7012 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R (R Z7764 u110 110) u118 118),(R u65 Z440 65)⟩,⟨Z1413,(R Z5051 u76 76),Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6188 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7144,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z692,Z4482,Z692,Z692⟩,⟨(R Z1761 u100 100),Z5477,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2738 113),Z6472,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R (R Z7250 u40 40) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7443 u94 94),(R u65 Z30 65)⟩,⟨Z1038,(R Z4742 u76 76),Z1038,Z1038⟩,⟨Z2066,(R Z5731 u96 96),Z2066,Z2066⟩,⟨(R u106 Z3010 106),Z6707,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z275,(R Z4064 u76 76),(R Z7685 u118 118),Z275⟩,⟨Z1304,(R (R Z4956 u76 76) u100 100),Z1304,Z1304⟩,⟨Z2351,(R Z6036 u82 82),Z2351,Z2351⟩,⟨Z3198,(R Z7040 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z485 u42 42),Z4348,(R Z7794 u118 118),(R Z485 u42 42)⟩,⟨Z1493,(R Z5127 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R (R Z6217 u82 82) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3376,Z7171,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z728 15),(R Z4532 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),(R Z5533 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2808 63),(R (R Z6527 u94 94) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,(R (R Z7270 u82 82) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R Z7581 u40 40) u94 94),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R Z4815 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),(R Z5763 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6914 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4104 u76 76),(R (R Z7712 u40 40) u94 94),(R u15 Z314 15)⟩,⟨Z1366,(R Z4989 u76 76),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6107,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z7079,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4402,(R Z7820 u40 40),(R u79 Z555 79)⟩,⟨(R Z1522 u22 22),(R Z5151 u100 100),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2623 113),(R Z6250 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R (R Z7195 u40 40) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R Z4580 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z5577,Z1897,Z1897⟩,⟨(R Z2880 u40 40),Z6568,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3683,(R (R Z7292 u82 82) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z147 4) 20),Z3959,(R Z7634 u94 94),(R u20 (R u4 Z147 4) 20)⟩,⟨Z1247,(R Z4859 u100 100),Z1247,Z1247⟩,⟨(R (R u106 Z2187 106) u110 110),Z5803,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u108 Z3111 108),(R Z6982 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4149 u100 100),(R Z7737 u110 110),(R u4 Z354 4)⟩,⟨Z1397,(R (R Z5018 u76 76) u100 100),Z1397,Z1397⟩,⟨(R u108 Z2498 108),Z6148,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4436,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5188,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2667 20),Z6292,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3522,(R (R Z7231 u40 40) u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4644,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1941,Z5621,Z1941,Z1941⟩,⟨(R u49 Z2927 49),Z6618,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3737,Z7333,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R Z7375 u118 118),(R u1 Z18 1)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4724,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z2009,(R (R Z5711 u96 96) u100 100),Z2009,Z2009⟩,⟨(R Z2991 u42 42),(R Z6668 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),Z4028,Z7666,(R u65 Z237 65)⟩,⟨Z1292,(R Z4907 u76 76),Z1292,Z1292⟩,⟨Z2312,Z5865,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R (R Z7018 u40 40) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4318,(R Z7772 u110 110),(R u65 Z450 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5088,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6196 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7150 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z696,Z4500,Z696,Z696⟩,⟨Z1783,Z5509,Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6484,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3602,(R Z7256 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3848,Z7452,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1051 86),(R Z4747 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2076,(R Z5749 u96 96),Z2076,Z2076⟩,⟨(R u63 Z3023 63),Z6889,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4076 u76 76),(R Z7689 u94 94),(R u86 Z287 86)⟩,⟨Z1308,(R Z4966 u76 76),Z1308,Z1308⟩,⟨Z2358,Z6072,Z2358,Z2358⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7044 u82 82),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z502,Z4358,(R Z7800 u40 40),Z502⟩,⟨(R Z1497 u94 94),Z5135,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6222 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7176 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R Z4540 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1822 4),(R Z5539 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u63 Z2820 63),Z6536,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3642,(R (R Z7275 u40 40) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R Z7590 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨(R u106 Z2116 106),(R Z5778 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3082,(R Z6921 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z320 15),(R Z4116 u76 76),(R (R Z7717 u40 40) u94 94),(R u15 Z320 15)⟩,⟨Z1375,(R Z5000 u76 76),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6124,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7100 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u4 Z567 4),Z4413,(R (R Z7829 u40 40) u110 110),(R u4 Z567 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5155 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6264,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R Z7215 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),Z4592,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1918,Z5582,Z1918,Z1918⟩,⟨(R (R Z2885 u24 24) u40 40),Z6580,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3697,(R Z7300 u40 40),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R Z3976 u76 76),(R (R Z7641 u94 94) u118 118),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1257,(R Z4864 u100 100),Z1257,Z1257⟩,⟨(R Z2210 u44 44),Z5811,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3115,(R Z6989 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u88 Z395 88),Z4156,(R Z7744 u110 110),(R u88 Z395 88)⟩,⟨Z1401,(R Z5023 u76 76),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6159,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7122 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2694 u100 100),Z6404,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3542,(R Z7237 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1951,(R Z5659 u96 96),Z1951,Z1951⟩,⟨(R u113 Z2940 113),Z6628,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3745,(R Z7339 u110 110),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7386 u118 118),(R u65 Z22 65)⟩,⟨(R u20 (R u4 Z980 4) 20),Z4732,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z2027,(R (R Z5715 u96 96) u100 100),Z2027,Z2027⟩,⟨(R u106 Z2997 106),(R Z6692 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z247,Z4036,(R (R Z7671 u40 40) u118 118),Z247⟩,⟨Z1296,(R (R Z4911 u76 76) u100 100),Z1296,Z1296⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨Z3175,(R Z7023 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z460,(R Z4328 u96 96),(R (R Z7778 u40 40) u110 110),Z460⟩,⟨Z1447,(R Z5105 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6202 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7155 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),Z4508,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1788,Z5520,Z1788,Z1788⟩,⟨Z2767,(R Z6495 u94 94),Z2767,Z2767⟩,⟨Z3615,(R (R Z7261 u82 82) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R Z7470 u40 40) u110 110),(R u1 Z40 1)⟩,⟨(R u86 Z1058 86),Z4754,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2080,(R Z5753 u100 100),Z2080,Z2080⟩,⟨(R u63 Z3037 63),(R Z6904 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z291,(R (R Z4084 u76 76) u100 100),(R (R Z7695 u94 94) u118 118),Z291⟩,⟨Z1330,(R Z4970 u76 76),Z1330,Z1330⟩,⟨Z2368,(R Z6088 u110 110),Z2368,Z2368⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R Z7049 u82 82) u110 110),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z512,Z4368,Z7805,Z512⟩,⟨Z1504,(R Z5139 u96 96),Z1504,Z1504⟩,⟨Z2594,(R (R Z6227 u82 82) u118 118),Z2594,Z2594⟩,⟨Z3415,(R Z7182 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z746 79),(R Z4548 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z5547 u100 100),Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z6547,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3651,(R Z7280 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,Z7604,(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R Z4838 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5784 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6971 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4134,(R (R Z7727 u94 94) u110 110),(R u79 Z335 79)⟩,⟨Z1388,(R (R Z5008 u76 76) u96 96),Z1388,Z1388⟩,⟨Z2454,Z6132,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7106,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4418,(R Z7837 u110 110),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5160,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,⟨Z3488,(R Z7219 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),Z4608,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5586,Z1923,Z1923⟩,⟨Z2902,Z6592,Z2902,Z2902⟩,⟨Z3704,(R Z7321 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u4 Z163 4),Z3992,(R Z7645 u40 40),(R u4 Z163 4)⟩,⟨Z1264,Z4868,Z1264,Z1264⟩,⟨(R u108 Z2223 108),Z5823,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R Z6994 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R Z7748 u40 40),(R u1 Z414 1)⟩,⟨(R u20 Z1405 20),(R Z5027 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2520 49),Z6168,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3271 63),Z7128,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z678,Z4464,Z678,Z678⟩,⟨Z1712,(R Z5432 u96 96),Z1712,Z1712⟩,⟨(R (R Z2698 u84 84) u100 100),Z6440,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3559,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5664 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2953 113),(R (R Z6640 u40 40) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,(R Z7343 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7395 u118 118),(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z990 4) 20),(R Z4738 u76 76),(R u20 (R u4 Z990 4) 20),(R u20 (R u4 Z990 4) 20)⟩,⟨Z2059,(R Z5722 u96 96),Z2059,Z2059⟩,⟨(R u106 Z3005 106),(R Z6702 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z270 u22 22),Z4048,(R Z7676 u118 118),(R Z270 u22 22)⟩,⟨Z1300,(R Z4918 u76 76),Z1300,Z1300⟩,⟨(R Z2344 u110 110),Z5942,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3194,(R Z7034 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z481 u42 42),Z4336,Z7784,(R Z481 u42 42)⟩,⟨Z1471,Z5112,Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R (R Z6207 u40 40) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7160,Z3352,Z3352⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4518 u96 96),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1809,Z5528,Z1809,Z1809⟩,⟨(R Z2777 u22 22),(R (R Z6520 u94 94) u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3619,(R (R Z7265 u40 40) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7569,(R u1 Z44 1)⟩,⟨Z1129,Z4763,Z1129,Z1129⟩,⟨Z2095,(R Z5758 u100 100),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6909 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4088 u76 76),(R (R Z7705 u40 40) u94 94),(R u15 Z302 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4980 u76 76) u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2372,(R Z6096 u118 118),Z2372,Z2372⟩,⟨(R u63 Z3237 63),Z7055,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4384 u100 100),(R Z7815 u118 118),(R u15 Z530 15)⟩,⟨Z1512,(R Z5146 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z6236,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z7187 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z750 79),(R Z4560 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,Z5555,Z1892,Z1892⟩,⟨Z2855,Z6559,Z2855,Z2855⟩,⟨Z3668,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3898 u76 76),(R Z7617 u40 40),(R u65 Z129 65)⟩,⟨Z1236,(R Z4850 u96 96),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5788 u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6978 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7731 u94 94),(R u79 Z344 79)⟩,⟨Z1393,(R (R Z5012 u76 76) u100 100),Z1393,Z1393⟩,⟨(R Z2477 u44 44),Z6140,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3259 127),(R Z7111 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),Z7841,(R u79 Z645 79)⟩,⟨Z1629,Z5168,Z1629,Z1629⟩,⟨Z2661,(R Z6286 u118 118),Z2661,Z2661⟩,⟨Z3496,(R Z7226 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z788 79),Z4620,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,(R Z5599 u96 96),Z1931,Z1931⟩,⟨(R Z2906 u118 118),Z6607,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3722,(R Z7328 u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4006 u96 96),Z7651,(R u1 Z206 1)⟩,⟨Z1283,Z4875,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5828,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3136 63),Z7000,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4174,(R Z7753 u40 40),(R u1 Z424 1)⟩,⟨(R u20 Z1409 20),(R Z5035 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2527 113),(R Z6176 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7134,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4472 u96 96),Z688,Z688⟩,⟨(R Z1736 u42 42),(R Z5462 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2707 49),Z6456,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z962,Z4704,Z962,Z962⟩,⟨(R (R Z1976 u110 110) u118 118),Z5676,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2965,(R (R Z6648 u40 40) u118 118),Z2965,Z2965⟩,⟨Z3761,(R Z7350 u94 94),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28069 ok28069)
