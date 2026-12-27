import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 8117477209723059650596) (lf 57349)) (node (lf 57728185999397) (lf 123157785346106) (lf 57728185999397) (lf 57728185999397)) (node (lf 16175079569) (lf 860280996443275272) (lf 16175079569) (lf 16175079569)) (node (lf 7986913395) (lf 129757338239064) (lf 7986913395) (lf 7986913395))) (node (node (lf 109960827576452) (lf 963877532305375248) (lf 8707809056576439468082) (lf 109960827576452)) (node (lf 64325255864371) (lf 900805692213428252) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 127558314950668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 828737102253850632) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243022086335799300) (lf 927851487487967304) (lf 1098987168514900038) (lf 1243022086335799300)) (node (lf 66524816023593) (lf 1135043453861691432) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 860288695038050342) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 945853783786012684) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1134986279256588304) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 9150593969139103825978) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 1098983324787834936) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 8117396136133673811988) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3342691) (lf 765703200144965670) (lf 1204363)) (node (lf 12550758539) (lf 136352864600136) (lf 12550758539) (lf 12550758539)) (node (lf 133605092909203) (lf 122604674023432) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 747672307484426248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 1597504) (lf 891813887195267128) (lf 1171471)) (node (lf 64324987297813) (lf 8265123215508996046876) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861148) (lf 891794096455729172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 891787498916200456) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1080983768276009050) (lf 1062970465587003480) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 9150512897748741242926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 1062972118746890278) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 111055640952844) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 113260167282716) (lf 4362346513) (lf 4362346513)) (node (lf 15638012103) (lf 1008923970718318656) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 129755190755388) (lf 8389533805) (lf 8389533805)) (node (lf 3391797) (lf 8707773011286746021908) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 891803991590617126) (lf 10000343173)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 105014500835340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 8559955857719852957704) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 927831143905607708) (lf 9003002001051137835064) (lf 7600842263877932630150)) (node (lf 9002839869819446395028) (lf 98960341893160) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778319) (lf 1099000914557960212) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 9003074032256896827400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 123154966773776) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1135006070465888308) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 860288695843356722) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 1098989367538040844) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 16107044904) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 8855419050058031251528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 8707610890496253411364) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 9003074050948594499626) (lf 11208417415)) (node (lf 100617462112403) (lf 810733699129049116) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248486510664) (lf 108858027065356) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781943) (lf 747672308961034248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 1062964968028782652) (lf 10134659219)) (node (lf 135801968320663) (lf 136347495432232) (lf 135801968320663) (lf 135801968320663)) (node (lf 827427) (lf 945860936114782244) (lf 827427) (lf 827427)) (node (lf 1056879) (lf 891802890870751244) (lf 1056879) (lf 1056879))) (node (node (lf 87971467575444) (lf 1116971880478474256) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 1135007169977516086) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 105015708975160) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178773) (lf 8560027921910960783380) (lf 3178773) (lf 3178773))) (node (node (lf 100617059360903) (lf 119858847760436) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322848423038629232654) (lf 9298276025712291807322) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 115461539430482) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 9002839860469435924516) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155655) (lf 3342685) (lf 945846087607533604) (lf 155655)) (node (lf 10920940896786378440712) (lf 13825065024) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131956429406352) (lf 1004403881100640264) (lf 131956429406352) (lf 131956429406352)) (node (lf 111830139851395719213236274) (lf 1044956066809110620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5033517067) (lf 13087506460) (lf 8707854092572713254962) (lf 5033517067)) (node (lf 29140480991253) (lf 1080949679992602652) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 134153237331980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 8117396129536604045320) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 99516339626117) (lf 1008916280780783688) (lf 9003074066341757288518) (lf 99516339626117)) (node (lf 136351858475188) (lf 9297996778346138517550) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 891817740720455718) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 1062947375842476044) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 8265069165716397735952) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9298276008120105762874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 108858027065404) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 891794094777925652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 828753596807315494) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 136353267253326) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 1062954524547579912) (lf 16443400341) (lf 16443400341)) (node (lf 13724936101522781798452) (lf 891787497707765768) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 14362632278) (lf 909828285704781880) (lf 5301739535)) (node (lf 101716973740181) (lf 9150666010240467468316) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 945837291984273428) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 909801897425715208) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 1135030264486920288) (lf 1099008059235991640) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 6863008549512073887796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 860288695306485802) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 127550328635404) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813469) (lf 136349911810076) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325832) (lf 1080987063388209216) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484331) (lf 909835989198389318) (lf 16980484331) (lf 16980484331)) (node (lf 3473719) (lf 1098959680724205588) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3252619) (lf 8560280133385698639910) (lf 1105927)) (node (lf 8781505959233624260750) (lf 837755296490520604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 93464864047116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547829) (lf 6567779555349635563528) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224996691971784716) (lf 1080953531236483100) (lf 909835981346619452) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 1008905279020367912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 828743699054886924) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025421) (lf 702640709391581200) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564855) (lf 9298059832039456702516) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 122607492366386) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 127550328864780) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927598900822020) (lf 109962840309806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 893003) (lf 9298167929425630068808) (lf 893003) (lf 893003)) (node (lf 16040911055) (lf 122609103208522) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 801730897652367396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3441023) (lf 891810587452342322) (lf 1122313)) (node (lf 102816619585683) (lf 8043591149838238384156) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 122609103093772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077785) (lf 8707610875103090622472) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 134148203937852) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1008916274136809512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13060808272824844976162) (lf 90166329540644) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 115457138689183988937637950) (lf 990882084149297164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 120956816408724) (lf 8043591143241168617488) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027664488512367419398) (lf 927843783054721082) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136905372803301) (lf 1004411580903374904) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 8560036929110215540756) (lf 3326229) (lf 3326229))) (node (node (lf 819750800901554310) (lf 138550545711156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 122609640030271) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 1044950569250971730) (lf 16175194345) (lf 16175194345)) (node (lf 3539279) (lf 990882084149493796) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1062939679261392932) (lf 1138821)) (node (lf 10994520702000933650442) (lf 16107044928) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1522266157846519826) (lf 891817738707189768) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16443662515) (lf 1062977062656868447) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 13087653934) (lf 891813885987225656) (lf 13624369291)) (node (lf 33538930286613) (lf 8265042150715703230492) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 738671709124853780) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 891787497708158984) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 810733704834072708) (lf 1117005970372755534) (lf 1044946171204403274) (lf 810733704834072708)) (node (lf 1531963) (lf 1008901980485582894) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1004418176765280294) (lf 7047258149) (lf 7047258149)) (node (lf 8658067521) (lf 909828284765110284) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 9298140877041540218896) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 1080973869248479296) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 122609640030268) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1062930883168141332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 9002839861568947552294) (lf 2483101701)) (node (lf 15906201765) (lf 131955757547606) (lf 15906201765) (lf 15906201765)) (node (lf 134155184259220) (lf 1098953083654496264) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549875) (lf 1044909887320064008) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 15033983072) (lf 9002920936257845018680) (lf 9731956875)) (node (lf 134702322573461) (lf 837765192095219752) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101304989) (lf 122605479329812) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 990866690986934280) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 98965710602256) (lf 9003074085033454960744) (lf 10537361555)) (node (lf 33539064504349) (lf 8855274923874838855732) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274567) (lf 122606955495466) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1044943972181000204) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 12214255656) (lf 303139) (lf 303139)) (node (lf 6107521035) (lf 1135043453861691456) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 122608834773062) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 9003074038853966594068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 828755793951522858) (lf 4765048839)) (node (lf 16107552912) (lf 981870486713860124) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 122607492284428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 7453223270889304653832) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 100066497314856) (lf 1062958370958917692) (lf 1187977)) (node (lf 101717107957927) (lf 102258876825640) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695200) (lf 105014366797860) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 945837291111350284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 9150287701274697891856) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 8265105214304626065460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454227497) (lf 1004418177570586674) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244301) (lf 1062977062656868364) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682161262724) (lf 136351119769646) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 893021) (lf 8265105228598277226574) (lf 893021) (lf 893021)) (node (lf 1974385) (lf 1044946171204460618) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 828752495416639524) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061023700435124228) (lf 734172510832263184) (lf 1062947375842558002) (lf 9740061023700435124228)) (node (lf 8929061901273753084066) (lf 6863008536317934354460) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 12818513932) (lf 121510733439131) (lf 121510733439131)) (node (lf 66527500640313) (lf 8707628889501600137224) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 963877535123947578) (lf 1062977062656868412) (lf 14161436819)) (node (lf 31339772813353) (lf 1008919572671741992) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876163) (lf 1044925280483532836) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 828753594659684364) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 9150422809263519252496) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 1135009369000771642) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 1004418177973239864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359007) (lf 6789203541226405904404) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707295297670) (lf 119858981978166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 122604673400840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 1099000918718709842) (lf 17248952557) (lf 17248952557)) (node (lf 3342675) (lf 7453376408669798318116) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 9003001990056021557284) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 117661166649416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16309215443) (lf 1004413776705437704) (lf 16309215443) (lf 16309215443)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957195) (lf 12483584058) (lf 990893079265771576) (lf 1140957195)) (node (lf 64325255864341) (lf 8265069172313467502620) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 860285395295158292) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 990866690986704904) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1117010363385823267) (lf 8707908148962381332554) (lf 14429642899)) (node (lf 102816351084699) (lf 8265042160611307880494) (lf 102816351084699) (lf 102816351084699)) (node (lf 958565) (lf 990896932522786854) (lf 958565) (lf 958565)) (node (lf 8657969249) (lf 1044936275599491084) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 100066027552796) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1008919572671742016) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 120952655151164) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 8707754996888236507156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 106501) (lf 3482023) (lf 990883183661121574) (lf 106501)) (node (lf 11142328850567594852366) (lf 131956428636256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 122605478772748) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 6124985639985762959368) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 89620666974236) (lf 1062950674377670712) (lf 13892706443)) (node (lf 134702322458773) (lf 1008901980485435432) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 1062954525352886292) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 8560280116893024223240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 109960827043856) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 963869282075672628) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 1062954526829281322) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 111056580591628) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 13825065000) (lf 1351843) (lf 1351843)) (node (lf 120410416439435) (lf 8043744296414825070664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 7748380198661611896868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 8560181056392919564330) (lf 11208302727)) (node (lf 92487031319406406334308386) (lf 1134992876326158364) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526963769417) (lf 12818284556) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 8560027915313891016712) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 119857706909736) (lf 1044946171204288572) (lf 3422724115)) (node (lf 135802102669479) (lf 109955995140136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564941984) (lf 891802892548751396) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606975708) (lf 747687700647411724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 927820693310341136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 9298167918430513791028) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 1062954527366152242) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457297) (lf 6789140490831622602772) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 12080119860) (lf 30239724199943) (lf 30239724199943)) (node (lf 1495254456089526284) (lf 9150566962934502342742) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13577380161132323242088) (lf 1062972121162809418) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 828752497295687716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110510650499207) (lf 837759150552727568) (lf 7748542335944778924082) (lf 110510650499207)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 120952655151116) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445145505848) (lf 801715506368626696) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 1080966176089964602) (lf 9002920943954426413126) (lf 1243008891726479364)) (node (lf 66524279136297) (lf 1135026961187029032) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 1099000915631702052) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 1062942977795899404) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 981863889644290064) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 9298086856935755857978) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621465800) (lf 1044940129259290680) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522847) (lf 8707664924895688933396) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 138550679928886) (lf 31338833174537) (lf 31338833174537)) (node (lf 16175079631) (lf 738665112055087112) (lf 16175079631) (lf 16175079631)) (node (lf 17248952553) (lf 127556167467096) (lf 17248952553) (lf 17248952553)) (node (lf 3277145) (lf 8560181053094384680996) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 8560199067492894195748) (lf 155653)) (node (lf 57727112224777) (lf 136351925076026) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429406408) (lf 860285394489851912) (lf 131956429406408) (lf 131956429406408)) (node (lf 7852679251) (lf 134153237332056) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 1080953530431176720) (lf 1044932977064869938) (lf 1138699)) (node (lf 33538661834789) (lf 927827290380304412) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 129755190755340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 7305739390291907379208) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626131) (lf 963880284506996808) (lf 9003002008747719229510) (lf 99516339626131)) (node (lf 136901614297269) (lf 810743594733699118) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990851) (lf 1004403883113906214) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 97862440861708) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 8043681215233716191248) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 9298167921729048674362) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 1098979471933562936) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3178857) (lf 801731997163995174) (lf 1335435)) (node (lf 15772115115) (lf 138551887888456) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 990896930509520904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 801715503818178568) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973579) (lf 13422362659) (lf 8117459206319666413624) (lf 1140973579)) (node (lf 93091568025198314593337380) (lf 9298140883638609985564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101305051) (lf 1004411578487455764) (lf 15101305051) (lf 15101305051)) (node (lf 16980598971) (lf 8560181037701221892104) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1135026965952036954) (lf 1098999263142838360) (lf 1269787)) (node (lf 1126004372998078634) (lf 9298086850338686091310) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241445) (lf 1098983323579875366) (lf 15638241445) (lf 15638241445)) (node (lf 17249050849) (lf 115454224334860) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 117658213859356) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 1117010363385823296) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314408036) (lf 129749620613180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 9002920916466635718676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 8707755006783841157158) (lf 11074084997)) (node (lf 11745419407) (lf 138555109113976) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 91265840758796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 8707529810309797806088) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 981891931620196380) (lf 8707908139066776682552) (lf 1187857)) (node (lf 1098977826827436180) (lf 900818886352863272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843423) (lf 860278799299035172) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 738671705165299724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 131951059927056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 7896107282434980642868) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1004403883919212594) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 1062964968028782604) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173218) (lf 16643981352) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1053962173196812426) (lf 9298140907827865796680) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 1004418179181199434) (lf 16175194319) (lf 16175194319)) (node (lf 3506497) (lf 9002758795676143108132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 828760191998033970) (lf 13355901063)) (node (lf 133602945179827) (lf 7379508363183486566428) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248956297288) (lf 122608834625548) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16577650871) (lf 747672310840082440) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 1116999921649516590) (lf 120952453791804) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 138546787123240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 945846088077295652) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 909817289648668684) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084564) (lf 1134986279256391696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834058006599) (lf 8265042165009354391606) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 101161445589048) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195157) (lf 8707601874500905631764) (lf 3195157) (lf 3195157))) (node (node (lf 127005875364007) (lf 123157382692916) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339945998) (lf 9150666047623862812768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 115455096979538) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408207) (lf 891802890870947876) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 8707809048879858073636) (lf 155659)) (node (lf 10920940896786378424328) (lf 14362001472) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131956429357200) (lf 105012487749640) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577896691) (lf 1062970465587028060) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 1335336) (lf 8707908135768241799218) (lf 11476787339)) (node (lf 64324987412517) (lf 1116978477548437532) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 134148203995148) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 8560117987306438590472) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 1117002671837872200) (lf 8707809069770579001418) (lf 10537312389)) (node (lf 136351858475188) (lf 900815587818078254) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315726437) (lf 1004411579695415334) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 1098976173398310924) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 8265105194513416765456) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 927851479636181056) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 122608834625596) (lf 15906726059) (lf 15906726059)) (node (lf 3424553) (lf 909808493555843092) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8117396146029278461990) (lf 1089541)) (node (lf 8633913991695749628042) (lf 138552290541646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482261) (lf 1062924286098661384) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250566708) (lf 909801896485683208) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301723147) (lf 14362894422) (lf 8117477220718175928376) (lf 5301723147)) (node (lf 134702591025331) (lf 9298239962830412316700) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832853149) (lf 1004418175557320724) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 8560199052099731406856) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 85771570872336) (lf 8707908158857985982556) (lf 3959644179)) (node (lf 35738222026805) (lf 837768491032854580) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611172) (lf 828755796300333098) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 1157563659344281824) (lf 129749620326412) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 15100813457) (lf 138548935098396) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1135030259721961536) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1004413780866187334) (lf 16980517101) (lf 16980517101)) (node (lf 3506487) (lf 8707854076080038838292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 8707908129171172032550) (lf 2617319431)) (node (lf 1433745) (lf 85766202261532) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 122606955347980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 6789140484234552836104) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 1116982328255512604) (lf 108857557303356) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 1080962874132037672) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 860288694903832612) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 81367887151116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 6641530507245635469328) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564847) (lf 7896134304032744914996) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 891817741525762098) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 129749620555788) (lf 3326217) (lf 3326217))) (node (node (lf 12148056197) (lf 113261375242286) (lf 12148056197) (lf 12148056197)) (node (lf 614413) (lf 9298239987019668127816) (lf 614413) (lf 614413)) (node (lf 16040911023) (lf 990902975072010314) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 7453286336677250744356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 909824986230259762) (lf 22541129293831)) (node (lf 133603213631667) (lf 8264952078723155656732) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 115461539381260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 9002758780282980319240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 100066497396790) (lf 1044956066809086012) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1080973869248479272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 122606553071652) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1044925280483049484) (lf 2105595) (lf 2105595))) (node (node (lf 120957017759892) (lf 8855247882485865283600) (lf 120957017759892) (lf 120957017759892)) (node (lf 12027736546106405347334) (lf 1008908577555349562) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132506789388489) (lf 909832140437930040) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 8707610881700160389140) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981531652258) (lf 102266795671606) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893197967) (lf 14965997631) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 1062964968028889170) (lf 1974511) (lf 1974511)) (node (lf 3162451) (lf 1044925280483246116) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1098968476817227812) (lf 1204357)) (node (lf 10994736881380318601250) (lf 16643981376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1522279351986053138) (lf 891787499385962504) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16577880275) (lf 1062977070374420584) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 12080930868) (lf 909828284765143096) (lf 13624500363)) (node (lf 64325524332597) (lf 8855337961075482624028) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369947) (lf 1004392886789505044) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410180968632) (lf 909801896486076424) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1062960569982320714) (lf 1237015)) (node (lf 33539064487979) (lf 1116988373153087534) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 105014501244966) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 945857082320945164) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 10469310492) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 1117002666804314176) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 12818513980) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 1098959680723976212) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73733) (lf 3408241) (lf 909818389160493094) (lf 73733)) (node (lf 1941669) (lf 136353804124246) (lf 1941669) (lf 1941669)) (node (lf 16376283284) (lf 1099000913752653832) (lf 16376283284) (lf 16376283284)) (node (lf 139104664576181) (lf 1062924286097981448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 16107724912) (lf 8707809059874974351416) (lf 9731956871)) (node (lf 101716973625493) (lf 95661806960680) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218653) (lf 990873288258060308) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 1044909887320686600) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 100065222246416) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 9297996781644673400884) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 891817740988891178) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 1062958370958917644) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 12482723880) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 8043708267617806041160) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 990900776048754758) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 6789149506826970382372) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 8117396148228301717546) (lf 79187223900077411688054791)) (node (lf 1466419) (lf 1008892084880736284) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 105015708942348) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130803) (lf 7748371176069194350600) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319057) (lf 102265520603176) (lf 945866977925742652) (lf 1319057)) (node (lf 101717107957911) (lf 900822184887795752) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450662432) (lf 90166329311268) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664527069) (lf 1044916484389896204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 9297861653864642740240) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 8265123228703135580212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642313) (lf 105015306551346) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260685) (lf 1099008059235991564) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 761869) (lf 9150593980134220103758) (lf 761869) (lf 761869)) (node (lf 62129856946281) (lf 1044957722653294666) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 7305739405685070168100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 89619861667856) (lf 1098976173398392882) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 9297978754052024352796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 6376062988) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943320) (lf 9002776794681489833992) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 1099005860212703292) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1117005965339246632) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 91263491948556) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 9298059835337991585850) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621465828) (lf 105015709204536) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 801722101559345172) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174565) (lf 123157516910646) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101190345) (lf 860268901815189512) (lf 15101190345) (lf 15101190345)) (node (lf 17248952557) (lf 120959097602136) (lf 17248952557) (lf 17248952557)) (node (lf 3424599) (lf 7748524313849688014884) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 8707908128071660404772) (lf 1204359)) (node (lf 12550791339) (lf 119860189937736) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 945830694914506760) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 1099008059235991647) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 13087752250) (lf 1044936275599523896) (lf 1140957189)) (node (lf 33538661720085) (lf 9150512887853136592924) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321693) (lf 1004400583371014164) (lf 6510321693) (lf 6510321693)) (node (lf 8255135803) (lf 1044909887320457224) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1117010368419266646) (lf 9003074068540780544074) (lf 12282159239)) (node (lf 138001260109995) (lf 8855337970971087274030) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 1004423674323501094) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 1062950674377408524) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (node (lf 5973286921) (lf 1080977167783411776) (lf 5973286921) (lf 5973286921)) (node (lf 7584194667) (lf 127556167467068) (lf 7584194667) (lf 7584194667)) (node (lf 3162419) (lf 9002902902068126203924) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 1044926379994873894) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 136354475212896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 105014366601228) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 6789068426640514777096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 1098979471933505592) (lf 11745222791)) (node (lf 828761849185206420) (lf 1135002771930857512) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794719) (lf 1062930883168428052) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 8707854069482969071624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 113259361976336) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 981883680853590068) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 1062972119015325738) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 990902974870536204) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 14362001448) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 8265105225299742343240) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927759) (lf 1062972120894373958) (lf 7449927759) (lf 7449927759)) (node (lf 3375425) (lf 747687704002871332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 1044928579018358826) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 6641611578635998052380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691900407449987498056) (lf 6375833612) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880279) (lf 8707601867903835865096) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 131952334995496) (lf 1062960569982206012) (lf 5570207763)) (node (lf 135802102669463) (lf 113254932676648) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 1004411579561197604) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 801730896981164044) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 981863889644093456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 9298239976024551850036) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 1062972119552196658) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 738671706776043540) (lf 3490065) (lf 3490065))) (node (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 1098989372571549770) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342663) (lf 8117396144929766834212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 89619861864464) (lf 8560199075189475590194) (lf 79174032212100)) (node (lf 33538930286643) (lf 8855274910680699322396) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410684874907) (lf 122610311200780) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 8560090965708674318344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243022086335799314) (lf 113260637044800) (lf 990900775847395398) (lf 1243022086335799314)) (node (lf 35737953542185) (lf 1080987063388209192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892515) (lf 860280998456541222) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 828760191729549324) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 1008885487811166224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007083520135) (lf 8265105217603160948794) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117024664621449416) (lf 1044936275599810616) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178789) (lf 9002812830075578630164) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999399) (lf 12482773050) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101190289) (lf 1004392885984198664) (lf 15101190289) (lf 15101190289)) (node (lf 1974505) (lf 127550328922200) (lf 1974505) (lf 1974505)) (node (lf 3293529) (lf 8707755005684329529380) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 8707773020082839044132) (lf 286725)) (node (lf 57728185999369) (lf 138550948364346) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159128375440) (lf 860288693024784392) (lf 123159128375440) (lf 123159128375440)) (node (lf 7852679219) (lf 134155384815704) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 1116999919636250640) (lf 1062947375842787378) (lf 2885787659)) (node (lf 33538661834773) (lf 981870486714056732) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 129749620613132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 7453313342881852227592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312403) (lf 981894683016511560) (lf 8707908146763358076998) (lf 10537312403)) (node (lf 12416630964) (lf 8264952088618760306734) (lf 12416630964) (lf 12416630964)) (node (lf 1990819) (lf 105014501015590) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 990889780730806284) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 8265042144118633463824) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 9150666026733141884986) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 1099000916973879352) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 8707691946493453205524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3211625) (lf 9002812839971183280166) (lf 1335443)) (node (lf 15771984011) (lf 117661569302606) (lf 15771984011) (lf 15771984011)) (node (lf 16443482323) (lf 1044940126038065160) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681396) (lf 828737101985054728) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1140973575) (lf 13423370312) (lf 8560181064089500958776) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 9150593952646429409308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218715) (lf 909808494965243924) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 8707754990291166740488) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 1080987066810892384) (lf 1062977062656868440) (lf 1946378259)) (node (lf 1126004372998078618) (lf 9150593962542034059310) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 1098969576328912934) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 5906071564) (lf 17249018097) (lf 17249018097))) (node (node (lf 6510092321) (lf 123155772080156) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 1117012562409111616) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 129757338239036) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 8707809040083765051412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 1044926379995103270) (lf 11074183301)) (node (lf 16040452263) (lf 783712100156768284) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 122606686879756) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 9002677715489687502856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 9003056044246666379320) (lf 9346855575561)) (node (lf 1098979476296204436) (lf 927840484519739432) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827035) (lf 1004393987374891044) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 765693303332175884) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 136349106503696) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 8265042163909842763828) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 97860763222066) (lf 16577781959) (lf 16577781959)) (node (lf 3227913) (lf 1098993765584617484) (lf 3227913) (lf 3227913))) (node (node (lf 10773348921001831055364) (lf 16912449576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 8855446071655795523656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 111063492919370) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 6789167521225479897124) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 8707691962986127622194) (lf 13356032135)) (node (lf 102816485367955) (lf 7600869292068403839004) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 111063492804620) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 8117315064743311228936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 127550328864828) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 927851479636181032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 1004418176631062564) (lf 942183) (lf 942183)) (node (lf 1007679) (lf 945846087204503564) (lf 1007679) (lf 1007679))) (node (node (lf 990879889489084564) (lf 810727102059282448) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834057990151) (lf 8265105215404137693238) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789404873) (lf 122607895019576) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277077) (lf 9002749779680795328532) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427527) (lf 131953475846196) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339913230) (lf 9298276029010826690656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 122609640079442) (lf 16175194349) (lf 16175194349)) (node (lf 3457359) (lf 909817289648865316) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375457) (lf 990882084149723172) (lf 9518673074317735018500)) (node (lf 1400875) (lf 14630469696) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 74773166522376) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1062972122370768988) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 1597480) (lf 9003056040948131495986) (lf 13624270987)) (node (lf 64324987412501) (lf 1134992876326354972) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321755) (lf 134155384815628) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315284664) (lf 8707691939896383438856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147990677) (lf 963883583041880142) (lf 9002956974950468698186) (lf 12147990677)) (node (lf 16644513974) (lf 927837185984954414) (lf 16644513974) (lf 16644513974)) (node (lf 7852597349) (lf 1004413778718703654) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 101159096745996) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 9150548910053085855760) (lf 1826971) (lf 1826971)) (node (lf 5973286983) (lf 981894675969933376) (lf 5973286983) (lf 5973286983)) (node (lf 16040943819) (lf 111057050353724) (lf 16040943819) (lf 16040943819)) (node (lf 3457321) (lf 81369766526996) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3178861) (lf 8560118003799113007142) (lf 872488965)) (node (lf 1400997) (lf 119861129461846) (lf 1400997) (lf 1400997)) (node (lf 16376365266) (lf 1062972116733624328) (lf 16376365266) (lf 16376365266)) (node (lf 139104933028083) (lf 74772696367112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723143) (lf 14631329882) (lf 8560199078488010473528) (lf 5301723143)) (node (lf 99517816152213) (lf 9298275991627431346204) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103053766813) (lf 105013293285396) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 8707773004689676255240) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 9664004112) (lf 9003056064037875679324) (lf 3959644171)) (node (lf 35738222026781) (lf 7379535397975390371892) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 1004403883382341674) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 134148203708428) (lf 3162371) (lf 3162371))) (node (node (lf 123156108116112) (lf 11677319208) (lf 123156108116112) (lf 123156108116112)) (node (lf 6107553867) (lf 1117024657037197376) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 1004418178912763974) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 8707908119275567382548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 9003056034351061729318) (lf 4764803079)) (node (lf 1974447) (lf 900805692213231644) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 105015306240012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 738665109706276872) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 1135014318951071772) (lf 990900775847247932) (lf 1224996691971768328)) (node (lf 93696104730989123407855654) (lf 1135006070465789992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695256) (lf 828752497765449764) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719085) (lf 891794094777597964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537319477261) (lf 6862891436130552741904) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222010401) (lf 8855364995867386429492) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908841) (lf 1004411580500721714) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 1044956066809085964) (lf 3178765) (lf 3178765))) (node (node (lf 15369412773) (lf 117659421818926) (lf 15369412773) (lf 15369412773)) (node (lf 6241738765) (lf 9298276015816687157320) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 1004423676739420234) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 801730899531415588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541129293829) (lf 3539327) (lf 97862440943666) (lf 22541129293829)) (node (lf 133603213598867) (lf 8855247889082935050268) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 115455096930316) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528305946681) (lf 7305676339897124077576) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 1062970465587003452) (lf 12013756563)) (node (lf 1515577) (lf 1117002666804314152) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 990882084351082532) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1062939679260966924) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 9297969740255699828752) (lf 270363) (lf 270363)) (node (lf 12027736550504451858438) (lf 1080966172667019322) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136904835899593) (lf 909828286174543928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 9002758786880050085908) (lf 3490077) (lf 3490077))) (node (node (lf 1035923583015338118) (lf 12214337590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 105012487356424) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 1062972121699680338) (lf 16175177961) (lf 16175177961)) (node (lf 3195219) (lf 1062939679261163556) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8560280132286187012132) (lf 1335429)) (node (lf 10994736874783047434250) (lf 16912449600) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1522279352254488594) (lf 1004411577682149384) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16577880243) (lf 1099005865245966440) (lf 16577880243) (lf 16577880243))) (node (node (lf 909820593553129611) (lf 13087703092) (lf 945857082320977976) (lf 909820593553129611)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869853) (lf 860278798225293332) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 945830694041911304) (lf 2056315) (lf 2056315))) (node (node (lf 5838659603) (lf 1008923977362178134) (lf 8560280153176907939914) (lf 5838659603)) (node (lf 94905178124558541550665770) (lf 1135002771931004974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 893029) (lf 91265841168422) (lf 893029) (lf 893029)) (node (lf 8658034785) (lf 101160975794188) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 95667980976156) (lf 1826959) (lf 1826959)) (node (lf 48933166964745) (lf 1135017065582231616) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 6376063036) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 7453376399873705295892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 945847186716327974) (lf 1409392645)) (node (lf 15839084708) (lf 138552827412566) (lf 15839084708) (lf 15839084708)) (node (lf 16376365204) (lf 105013292728332) (lf 16376365204) (lf 16376365204)) (node (lf 16443662517) (lf 1098953083653816328) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 16644595832) (lf 990893079266000952) (lf 13892722831)) (node (lf 134702591025317) (lf 900815587817930792) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353181) (lf 1044940126843371540) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 1062924286098604040) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550643867) (lf 102264245534736) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 900818886352961588) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798663) (lf 105014769680426) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1098987168514752524) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 524328) (lf 352291) (lf 352291)) (node (lf 12175328519692063694858) (lf 8855365006862502707272) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211047) (lf 1044943978019749958) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 747687702123823140) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 1044928579018129450) (lf 9597689991)) (node (lf 32439284441139) (lf 1080949679992406044) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 101161445556236) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 738665111585325064) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 10939269160) (lf 111056580591676) (lf 1204243)) (node (lf 135802102669491) (lf 1008908577555300392) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248821469) (lf 122606552842276) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 1062930883167813644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 79169132494864) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 9298140896832749518900) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 122607492595762) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 6125057704176870785044) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 100067638165556) (lf 30239724216359) (lf 30239724216359)) (node (lf 892941) (lf 9298167932724164952142) (lf 892941) (lf 892941)) (node (lf 70926084186217) (lf 1062960575552520266) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211591) (lf 7453313358275015016484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 107212047712272) (lf 891810588660383794) (lf 79791760605864921497911300)) (node (lf 8929061900174174208146) (lf 837755296893321244) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 14965997580) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943288) (lf 801715504489578504) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 1008908582051905594) (lf 1099008059235991612) (lf 1220629)) (node (lf 35737953558569) (lf 1117010363385823272) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 1098983323445657636) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 1044926379994693644) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 900799095143661584) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 8265069188806141919290) (lf 113812943986823) (lf 113812943986823)) (node (lf 1080992019110461640) (lf 122607895248952) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473695) (lf 801722103438393364) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174932169) (lf 1004384089891045384) (lf 16174932169) (lf 16174932169)) (node (lf 1974509) (lf 120952655151192) (lf 1974509) (lf 1974509)) (node (lf 3178841) (lf 891802892078989348) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 9003056033251550101540) (lf 1335431)) (node (lf 11745452171) (lf 123158724870216) (lf 11745452171) (lf 11745452171)) (node (lf 16309248211) (lf 1004418174752014344) (lf 16309248211) (lf 16309248211)) (node (lf 9224480056519836713138) (lf 1099008066416705644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946296333) (lf 524323) (lf 1062950674377441336) (lf 1946296333)) (node (lf 64325524299813) (lf 9298086840443081441308) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 1004403881905946644) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599027) (lf 1062924286098374664) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 1062964968028831826) (lf 14429642887)) (node (lf 138001260109979) (lf 9298059828740921819182) (lf 138001260109979) (lf 138001260109979)) (node (lf 827429) (lf 1044940128051331110) (lf 827429) (lf 827429)) (node (lf 8657838145) (lf 1098979471933243404) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 10469507100) (lf 4362346525) (lf 4362346525)) (node (lf 7047028745) (lf 1117005965339246656) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930661) (lf 127550328922172) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 7748542319452104507412) (lf 3309875) (lf 3309875)))) (node (node (node (lf 172037) (lf 3539313) (lf 1062940778772791334) (lf 172037)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 90166329114636) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 666607515668217864) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 89620667170844) (lf 8560280143281303289912) (lf 13892706439)) (node (lf 1098979476296319140) (lf 819754091852234792) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778331) (lf 1062972117538930708) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 8707908112678497615880) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 117657408552976) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1008905279020466228) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 1098971775352168490) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1044946171204288524) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 14630469672) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 9150548940839411433544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 8117315080136474017828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 1062942977796276266) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 7600842270470639566876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549291054346977352) (lf 14965768204) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577880247) (lf 9002749773083725561864) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 136350381572136) (lf 1098989367538040892) (lf 5570453523)) (node (lf 100617327796375) (lf 123151745286184) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 909832139095752740) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 828752495148040204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572230805) (lf 1008885487810969616) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 9297996782744185028662) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 1098983324385181746) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 7453223277486374420500) (lf 3522833) (lf 3522833))) (node (node (lf 88859811084653856798556166) (lf 113261777895476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 9150593986731289870426) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 1098989367538212938) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 8560118002699601379364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 900827137522073616) (lf 8707773027779420438578) (lf 900799099506311300)) (node (lf 31339638579237) (lf 9150422815860589019164) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855771) (lf 127556167467020) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554745) (lf 8707664918298619166728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1243022085866012676) (lf 123156241842240) (lf 1044943972181147718) (lf 1243022085866012676)) (node (lf 66524816023605) (lf 1117015860944044072) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 860285396503117862) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 97860561813516) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 1080943082922835984) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 8265123232001670463546) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1062954527768805432) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 828743699323617300) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241161) (lf 109963645616186) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079625) (lf 860278797419986952) (lf 16175079625) (lf 16175079625)) (node (lf 2105585) (lf 129755190755416) (lf 2105585) (lf 2105585)) (node (lf 3342681) (lf 7748542328248197529636) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 9002920925262728740900) (lf 90119)) (node (lf 10920940896786378440740) (lf 13422362688) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 131955221397648) (lf 828737104602660872) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 1044956072647655516) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 10940022812) (lf 1098976173398622258) (lf 5033271307)) (node (lf 64325524299827) (lf 1008892084880932892) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 129757338238988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 828737104132898824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147925139) (lf 1008916278633300040) (lf 9003056051943247773766) (lf 12147925139)) (node (lf 136351858475188) (lf 9297969756748374245422) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 122606687060006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445859000902036996286) (lf 1044932977064558604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 7896134284241535614992) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 9298239979323086733370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 108864469516348) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 9002839851673342902292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3260777) (lf 828753594928267302) (lf 1597587)) (node (lf 102816082649227) (lf 123159127523406) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787605) (lf 1044909887320743944) (lf 14832787605) (lf 14832787605)) (node (lf 13724918087124272316468) (lf 74770817318920) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154255887) (lf 13826023502) (lf 8707755016679445807160) (lf 3154255887)) (node (lf 101716973740197) (lf 9298167905236374257692) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709890977949) (lf 1004413777510744084) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 9002902895471056437256) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 1099005860212703320) (lf 3959660571)) (node (lf 1126004372998013082) (lf 9298167915131978907694) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 1099000915765919782) (lf 15906676901) (lf 15906676901)) (node (lf 17249018081) (lf 120952453562380) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805813393) (lf 131951865233436) (lf 10805813393) (lf 10805813393)) (node (lf 15638012041) (lf 1135026961187029056) (lf 15638012041) (lf 15638012041)) (node (lf 16175177963) (lf 134155384815676) (lf 16175177963) (lf 16175177963)) (node (lf 3424567) (lf 1062930883168370708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 90169886703749) (lf 3342709) (lf 1062940778773020710) (lf 90169886703749)) (node (lf 16040452239) (lf 810733698323644444) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 105014769303564) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 6125057697579801018376) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224988445433233416) (lf 1008913529384468508) (lf 9003074058645175894072) (lf 1224988445433233416)) (node (lf 1499191) (lf 981883680853491752) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 860285396368900132) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 801722100888010764) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944730714125) (lf 138548129792016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 8855337974269622157364) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 97862910705714) (lf 16577781927) (lf 16577781927)) (node (lf 3260681) (lf 120952453791756) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 11677466670) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 761931) (lf 9150593976835685220424) (lf 761931) (lf 761931)) (node (lf 16040943791) (lf 111057050468426) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 6789203550022498926628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 9002839868166017318962) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 7896017197248293535772) (lf 133603213615283) (lf 133603213615283)) (node (lf 104575551798932480008470554) (lf 111057050353676) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 8560036922513145774088) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 129749620555836) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 981894675969933352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 105014367027236) (lf 942187) (lf 942187)) (node (lf 974959) (lf 90165859352588) (lf 974959) (lf 974959))) (node (node (lf 120957017759898) (lf 7600869285471334072336) (lf 120957017759898) (lf 120957017759898)) (node (lf 12027736550504854519879) (lf 900822184887844922) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136904835915977) (lf 891817741928415288) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 747678906030800916) (lf 3293461) (lf 3293461))) (node (node (lf 127005875298439) (lf 136351522422836) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893198023) (lf 9298276037806919712880) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 1044950575089516626) (lf 16175194345) (lf 16175194345)) (node (lf 3490127) (lf 90165859549220) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1044925280483475492) (lf 1106053)) (node (lf 32438747488267) (lf 15033172032) (lf 32438747488267) (lf 32438747488267)) (node (lf 1522279352254513235) (lf 122604673794056) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16443662547) (lf 1062977068226936936) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 11678277678) (lf 9003074055346641010738) (lf 11476885643)) (node (lf 33538930286629) (lf 8043681221830785957916) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 860277698713649172) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933496) (lf 9002839845076273135624) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147925125) (lf 1080977171206242382) (lf 990902974870650954) (lf 12147925125)) (node (lf 16644513972) (lf 963865983540789294) (lf 16644513972) (lf 16644513972)) (node (lf 860261) (lf 945860936248999974) (lf 860261) (lf 860261)) (node (lf 8658067553) (lf 891813885987192844) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 9150566924451595370512) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 1008916274136809536) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 122609103093820) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 1044916484390223892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 8707691956389057855526) (lf 1409359877)) (node (lf 1941675) (lf 123159664394326) (lf 1941675) (lf 1941675)) (node (lf 14765670548) (lf 1098983321566609416) (lf 14765670548) (lf 14765670548)) (node (lf 16712114419) (lf 990866690986311688) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 15033720928) (lf 8707773031077955321912) (lf 5301985295)) (node (lf 134702322573477) (lf 810743593928343592) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980386013) (lf 81370236518420) (lf 16980386013) (lf 16980386013)) (node (lf 9298289549712696230074) (lf 8707809033486695284744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 95667175669776) (lf 9003074078436385194076) (lf 6107389979)) (node (lf 68723839311931) (lf 8264979113515059462196) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 93464864194602) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 909835981346619404) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 12080021544) (lf 1335331) (lf 1335331)) (node (lf 7181295691) (lf 1135039055815114816) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 108858027212870) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 9003056024455457079316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 801734196187250730) (lf 4764852231)) (node (lf 1974417) (lf 927827290380107804) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 97862910623756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 7305649318299359805448) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 98966985670696) (lf 1044943972181000252) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 837769590141796392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537184) (lf 1004403882979688484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719069) (lf 909808493555515404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 702640711002193936) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 9298086853637220974644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454243881) (lf 1004413779524010034) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195149) (lf 1062970465587003404) (lf 3195149) (lf 3195149))) (node (node (lf 15369281669) (lf 123156980039726) (lf 15369281669) (lf 15369281669)) (node (lf 7315480589) (lf 8043744299713359953998) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 1044946177043005514) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 9002812838871671652388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 13087408144) (lf 1044932977064640562) (lf 40134926016521)) (node (lf 6863008549520194945170) (lf 9297969746852769595420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 122609640030220) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621024345) (lf 8560054936911655288840) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14161240211) (lf 927843788759089210) (lf 1098999263142838332) (lf 14161240211)) (node (lf 35737953558581) (lf 1135017065582231592) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 1044940127917113380) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1098968476816801804) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 837748699823554576) (lf 270359) (lf 270359)) (node (lf 12027736550504854511622) (lf 1116994970222854202) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136905372803273) (lf 1004413779926663224) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522845) (lf 8707628896098669903892) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165199) (lf 74773166129160) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 1098993770618060882) (lf 16175177961) (lf 16175177961)) (node (lf 3277139) (lf 1098968476816998436) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8707854084876131860516) (lf 1597573)) (node (lf 10994736881380117200906) (lf 113263120072776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698602707) (lf 909832137216704520) (lf 14698602707) (lf 14698602707)) (node (lf 16846315731) (lf 1099005860212703327) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 13087719478) (lf 101160975827000) (lf 15944059559947)) (node (lf 64325255864357) (lf 7896134290838605381660) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 74772696760328) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 1080981571400237142) (lf 8707854105766852788298) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 7600959373956556062766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 122606687289382) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 990893079265738764) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 98966515908636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 963883575726948416) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 14965997628) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 8560181044298291658772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 91265371176998) (lf 2483134469)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 81370235961356) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 6051198663690790535176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 16913031292) (lf 1044936275599753272) (lf 11745222795)) (node (lf 134702591025301) (lf 927837185984806952) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 1062930883168165908) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 1098953083654438920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 9664200720) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 927840484519837748) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 1044940128319766570) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 945866977925742604) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 13422362664) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 9298086864632337252424) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1044943972181205062) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 7453232293481722200100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 1098971775351881770) (lf 10134560903)) (node (lf 63225878470707) (lf 1116978477548240924) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882121) (lf 122607894986764) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 8117306057544056471560) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 117658683621416) (lf 990902974870536252) (lf 1543675923)) (node (lf 101717107859607) (lf 1135009369000722472) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304993) (lf 891817740586237988) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606975724) (lf 1098959680723648524) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 900799095143464976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 8855446060660679245876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129453998121) (lf 1044940128856637490) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408145) (lf 6567779561946705330196) (lf 3408145) (lf 3408145))) (node (node (lf 25841275035655) (lf 102266661453876) (lf 25841275035655) (lf 25841275035655)) (node (lf 7315628045) (lf 8265123247394833252438) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242088) (lf 1062960569982378058) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260743) (lf 7748461263454904713252) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152082650513412) (lf 878297594512916496) (lf 9002902918560800620594) (lf 9740205152082650513412)) (node (lf 8929061901273685835922) (lf 7379535384781250838556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 120959097602060) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950812216) (lf 7305712368694143107080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004465171) (lf 1008913531397734458) (lf 8707773038774536716358) (lf 29139004465171)) (node (lf 66524816023607) (lf 1008926169741606952) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 1098968476817285156) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 828755793682972684) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 927820693310537744) (lf 778267) (lf 778267)) (node (lf 127008023060679) (lf 9150512904345811009594) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 990893079467360312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 8560090972305744085012) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 136351656640566) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181585) (lf 860277697908342792) (lf 13893181585) (lf 13893181585)) (node (lf 17248952553) (lf 122610311200856) (lf 17248952553) (lf 17248952553)) (node (lf 3211609) (lf 8117459195324550135844) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 9003074047650059616292) (lf 1597575)) (node (lf 15772016811) (lf 131954818023496) (lf 15772016811) (lf 15772016811)) (node (lf 14698569875) (lf 74773166751752) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 738665108095467528) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 1335360) (lf 1098979471933276216) (lf 9887580933094851559428)) (node (lf 64325524299797) (lf 8265105201110486532124) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369885) (lf 122605479100436) (lf 8389369885) (lf 8389369885)) (node (lf 16980599019) (lf 1098953083654209544) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1008926176385433690) (lf 1044956066809086040) (lf 14429905047)) (node (lf 138001260044443) (lf 8265069182209072152622) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 1062954526560845862) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 108856349261836) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830173) (lf 109961632350236) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745161) (lf 1135020364117164096) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194661) (lf 129749620351036) (lf 7584194661) (lf 7584194661)) (node (lf 3375413) (lf 8560199058696801173524) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3539315) (lf 1098969576328626214) (lf 303109)) (node (lf 11745452175) (lf 136355548954736) (lf 11745452175) (lf 11745452175)) (node (lf 47834326425623) (lf 122606552645644) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 7305577260705321746440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 900827138327379996) (lf 8707854095871248138296) (lf 13892968591)) (node (lf 1098979476296319124) (lf 837768490630152232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778327) (lf 1098983322371915796) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 9003056017858387312648) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 119856431841296) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1080962874132135988) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 1099000916034355242) (lf 15638257831) (lf 15638257831)) (node (lf 3457287) (lf 1062960569982205964) (lf 3457287) (lf 3457287))) (node (node (lf 1466531) (lf 15033172008) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 8265123239698251857992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 8560036937906308562980) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 8707908131370195288106) (lf 13355835527)) (node (lf 102816619602099) (lf 6862999529118679597084) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248956297302) (lf 108864469516300) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781975) (lf 6789149491433807593480) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 927848737299611694) (lf 1044950569250865212) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 131948912050216) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 1004413778584485924) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 90163980304396) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682645) (lf 1080943082922639376) (lf 121506840682645) (lf 121506840682645)) (node (lf 178127595175940) (lf 900819985864589366) (lf 178127595175940) (lf 178127595175940)) (node (lf 108807456308923179341512744) (lf 1099000916571226162) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391763) (lf 738671708655091732) (lf 3391763) (lf 3391763))) (node (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339946054) (lf 9298167939321234718810) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200723048) (lf 1099000918181838922) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391821) (lf 8707691955289546227748) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109960827576454) (lf 927831143100301328) (lf 9002920932959310135346) (lf 109960827576454)) (node (lf 31339638579221) (lf 9297996768450533867548) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407790235) (lf 127550328922124) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 9002812823478508863496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836931262867980292) (lf 131952334995520) (lf 1062958370959065158) (lf 10182836931262867980292)) (node (lf 66524279119913) (lf 1135030259721961512) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925315) (lf 1004400584578973734) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 891810587452260364) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 1116971880478670864) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9298140900131284402234) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 1062972119954849848) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 828743701202665492) (lf 3227941) (lf 3227941))) (node (node (lf 31338833158153) (lf 117660227125306) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101141137) (lf 1004393985495842824) (lf 15101141137) (lf 15101141137)) (node (lf 1990771) (lf 129749620613208) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 909817290588504100) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192a3c5c84f0f151e9e42787a6a513086c1905287826a0582942c14f1c654a0e0f481eb001e13ac0e85281807a49fe313927d86be49ee3e78844a4f3036492852778ece211293ac13f010149ce02c8065075149c60328549071149be0df86a30d3a09da05dc0bb016e00a200fc4f9003e4742936c4bb0e3a133a935c4af09b144fe09e913e93df27bc4db526985ea2662933c6a1095a1b62932c19d065a049c0ac5263827e02c40cb52618a3e15da92fc19f103205643b7c7c70edd48fe0d2923ea4bb1a8c191422984520c8a269c4bb09a516fe2e085bf0a0d496e408884d909e213217cc2f9136a0bdc4d842f985f20c044f652598a7e15ca92bc05924ab010403d4f4187920f547a052538dda1bd436a5251807a03f4927d20706bd49361ae8432a49704cc0b052498e4216ac36b5247898e197c1bb844ea48b1c848dc922f0a0d490e1d483e7071149061968a02a47f12ec38e84cf237e0d5291ec35b0b2a141a192c347064948ee021805900f51e4e3dc879293ef27dc4e182f5142548e600b801f00f548de9179230a46b006c03d422784ee00a41139233827a0c9a918c05903dd48be2a385430e0d48b610d832284b706dc12d522b8d460c928dcc721237127be4f782f5140d20a6414874990161d223eec1bb0a7e07aa3cac7dd0f2948a6053823a864f0d1c1935227868e1a8c1935225826a059a911c50f0ac148862e585c70a0d487e0da8085042d48761d483ed071143f61ce839121f93cee79d921d07923d3a90ec3c71e75486e1ce8f3f8a1e0d7a79dcf3f07a23cea90cd15113ce275417b89d8a42f011408852158dea1bac3485213868e18343088322a42306d40448216a41f183c21747cf90161f3a906c5290c95482e06d803b054246148bdd17b01f91d9e4058766a41317e42f48706a40f1f443b4c7b90ed148161e883d31c65480e27a84f70d5d45562a49154a403147c29f91d2a3ff1bec37b86f503c60bac0c78248a3fb177442c885b106547ee3888352a3f312ec38c84d0a3db06e415c91eca3ef1e6c3b051f5a3a61c7c38351f386b213242638388a3e319fc34387068f37214c3cd51ef83720acc8f6c04503a147ae283862d0b5d47a60788422859f0d0c16751e78e861f2a8dec33f237947961ac805f017e0e220f6c1bb00ca09140f651e385a245528f0c13702660efa8efc7bb23bb21943ca51db897613440ab91d9901e475e42d876aa3ab1f743f051d38d3e1a7428351d1837607b28aac1bb22a9473e2c883c1077a008c3528506a39b148431c8572a39714843428572a39305d406451c7825211aa8e2c5b90bbd470e2dc81d50475470625d81a5237a13448dfc7c3102b205c40a51bd834a0d5a8ddc3470d5646e62df8706a36f130c25884d8a36b13141a386ad0e0d46ce2b38688a36318e436c416b8c3603c4139416982d205f40b551af851a036407f51ad8a22071a8d5c53700a20db28d4c1f5234f44f48d2c07523471df43a1c8550e8507160e290b70a3e46528d0c3cb1e291ce63c187390f9e0d7a8cfc7c906bd1a4e35187068d1f1a4c376868e838b071474385091e2a00b41ce835f038a3a1c78a802d0a121f3c39c8783232642e42938fd92333080c89e51978e5e1f220e2d1932172149c7ec9199232e42ec2849097038a46720e1c1b10385466e0d88037039107163c187390f9e466c7ec803f038a142427884eb06be0e2c1c790a1070a0f9c78a83cb215146760d8829d03914666293803f1fb107160e280391e2907168cc81c51fb2466e2939194838b016481481b30a1207dc0e2519980b642843c187390f9e14241c7835ea31b1ae4314478fa31a1e3a8cbc525232b42e48c9c3d51e294646026836a8e6b1cd44218628a31f198c08f82e6a31b214c3e4518b8ba2101a8c4c039036a14740e251878c321ab413a51858a360a840e451838cc6047c22651818c0645fe06d8414a2fb03fc8bdc7810ecb20bc3b2517982f6200442d8772a2ef19ec340870681031a84242407f8102003c03f516d86b645b28bac53f05ae01840f7517381c604428b6c59501260f023c4c6ab0645001600280030f11038e07180e1032d1e1e2b0916d0f0d1b7e26485cd07e11b7636e86eb0dbd45c60318028a29f06fc158914e8f13181412d473d8e7a1e223ecc80b0fb11f7643288308fa7214c3ee472f8e5e1f4a8b7c7d322db214c411516b90a61e3a3f7c7350fdd2096298836a8e631cc441247d58e621f528b4c3a10ae9459e1198f2aa2cb17ec2ba516390a61e1a8b0c5330ac1457e066915d90261d6641c8758a2b7046408e8028a2b3046c08b8028a2af029c065515580ca07ba1aac33f06a9454e15480e504e545468a8915305e627b28a9ca1322a30bf417789f6a29f03943088272a29b05fc0c38166a1570f4c1e590aaa29704cc09b83c2a15f0f2c1ea90aea2931bcc378815d02be065a8a3c1810312059a8a2d0c1053a3f6a8a1d1431e560f4c876514387aa0f447934ea1871e0e741cc8ea0a27b06c40e2513b837613dc13581f0a27344ec89e9138a2833bf476f828b1e5944f689e8fef04fa41ca89fc6f30dd60884193513ba2760a4c13d828f1f9d44f614082971f9144e689c913ba2760a1c14e8fc6a2773f841419066a2733f44831828b213d44de02e8061032d44d689a8f4b07a6448289ac3d507a23d1a899c1a506a5) (ReplayFast.packedGroup 6 0x17f48db53498aae01bc2ed921b01994d1e16e8272a68b065c16e82488ebf1d643af47e390021f8a9a1c8310bb94d0637686f50db54cfe39186a30db54cf632d8706a6770eb499cc5bd07c54cde3538325266b185438353338b7a08e2998c561265f1cc43be532da2960fc2995c7c3102a134a994c6ab064d4c9e35084a50db54c9625786da93ef1c8c4fb5323814e16e491452e986764ba2958d2b101914c8605380c8a63f1bf4124531d893a1c3c268531b902620dc3ac880d23ba029c2dc91c510ce07f4065531986764bca98bc711262b0d543629313905e1ef2988c1a5252d4aee95d85dca61f1c64952929ca5f31c6c97c530d82ea4bf2985c7850fa14c268ae84d28eab47743aa53078d360eb42355305843e165a981d15905d14c0605783e4a5e7067497952ff8d5a1222966c5b725994bf61aa92d301914bee2dc92f9a5b24bde96285dca5bb1684386849f02521a5c1d686c525ba11aa97ac6c50edf1dbc43052f3893a4a5a978c12f08d54bbe02c91d0a5db4a9426851c9a392056a975c53f23a14ba63888354a5cf04dc24352e58b6e0f8a971c549070d4b86094849725bf1a5c23552dd8f72217a3fec7690ff91b860a086ad090d178637e844e8bb7178437085daa5b7067c26852d9833a4b5e38d8354a5ab1b1437185dca5a71d6c3e152d18e3a0d52967c04303a14a5e38e9296a59b02a41f152cb8a4215da964c8370bbd47660ad91d909a14b1e3508486a58b1f1441e52c38e5a1f22960c1ab09b14afe0219262a57b06ac4fb52bba566134a95cc1a909b14ade2db85dea56b1344959c81510754ac63f08754a55f034403f52ad8aae4712955c5bd04754aa63f787cca54f1a5c23452a58d8a4a8e417880ea54345740655289a5120d4a94bc35525131f0c40a84d08f271e4c3ba526b808a498e29181d0a48b015402b8196a4871cdc3b852378a3e15ca8afd15f253948b60bd881ca45303242ee921b8eba20f2905c01900f5480628c927ea3f7147c92c51eb86e2113a8edc69710a5473e05480caa38f20dc2ee51c181e2186c13a51b983764912113c1bf044d46ce1ad9242a36314948f551af83764a5a8d6c1bb246d46a60cf91daa33b00c48d45185805e03f28abc33f238144ce1a3928893ef130c935486d898a498a114c34b045121ae019921a90d31a7c8dc4867868a48a2432c34b2459218e17c89f690b706ec9004859867e47ea42ac1b12415214e25e91c6909f00ec8c248498a364672421c1b1235920fe1ad91ce907300f48d748178caa46ca405c71f23610d5e19f835684730d1411c4213836a084a10bc1b5042d08660da8218842b06d410a48058342455a268c4bb09a1077e0d981de83bb06cc0ee423b868a08ea166c34305990c561a08314838f06c40e34211836a08420e4c1b1039109760db825c84b306dc12c47c7867e44ca1a9c33f06a50d4619f8350869f0cfc1a74467897a119a235c4bd08d50f8e26083e28e7f1f1c39f47c58f8e1f123dbc7c70f6d1eb63e387ac8f331f1c3cc475d8f8e1d720bdc81702f51db640b876c8fcf205c3f347b9902e20123adc8170eb500363dc800c8f0b1ee43c2474b8f721d2a39bc80b0e6d1fee40587fa80a720e40294837907220da3f2c8390fc91e3641c878c8fe7213c3f940df90b6037a417c85b10b1200642d88008fbf216c3ef47b190b61ec23d0c85b0f411de643287788e77219439d47ff90ca1ffa3f0c8650fc11ebe43287ae8f4721943d14821905e210a3fcc82f0ff11d4642487508fef21543fb477790a61dda396c8530e591fae42987ea8dd321b4374481f90ce1ba240ec86b0dd1206e43486e88ef3218c3744609907e1822274c81d09d11dde40d84e88eeb20842744771903e13a20bdc77702f51d7e3ba817a8e7f1de40bd473b8ee205ea06fc75f01bd014e39f8052801b1cec00647378e6e0032399c73300191cb6396800c8ed7067c25d84d1101e216c3b5812702b2216434c86c3101a4a7e43287af051a0c5e1a0831688d312f42344441897e11021f0c4c107c10f7e26083de87cb13041f244cf8976133a266c4bb099949d62629274a4db0694936525d868e4972040c4c5010148c60dd9230a47b06f491e522b868e48aa8f1c54923c54a760d191f8a37b1c748de52118b0648428f0c35b23c147a630d91e8a36f06a48db5187837e461a3c4c3470f1109261a5824883a306e40e843f189920fc2240c4c509010f161ad83c4877f0d6c1df43bd86b60ef28a9c1bf22a50b961a482e485d30d2417442eb86920baa194c34706510c8e1a3832286430d1c19041ef837607ba0f5c1bb03d507c60dd81f084df06fc1374273837e09ca211c35d084507a60dd81e8870f0d641c34451898e1142227c4c7089d1136263844c85c70d2417142e786920b9a13bc1bf04ed09c60df827084eb06fc13a422b837a08aa1c4c35907110e161ac838487030d641c0438386b20e0a1e0c35b07810f0e1ad83c28893131c224444b898e112a26cc4c309b112262628488890b13142424483898a120a243c4c5090d452e1ad914aa4e30d6493851ed8a5247b28c1c4c7230505ae0df816aa31f0d248c75175837645d294dc041246a044294cc5210c954a5e8aa81ef0a7e0ea20f6c54903d91dce3b9817aa52b00f41af5293807a036c948d24f01fd4a3e06d9250a51b14842b9928b89ee)) (q (ReplayFast.packedGroup 6 0xd241a5827104de13dc00d81f09a970d1c1a48d4b282a36f2a1acd09071e0e74a1854339c1e0f5463e542d871e50b2a18d3e1182150be01f942d8e7244f2a15c031261550a61a3834b284f1654049822aa84b0e74026918aa84716043bb542184f20c12a0fcd1924ee461268cc50d051a3462a0ec7ef0fad4cc628893311085506e38e848d22ad347e37983490e02347aa0cc93305ee24da8c5c0770e861df489e4d1f861a0c1432086889a3b0f6c061918a9a3318146804d138de61c043448d571aa635741cf8669144134261a4834b1987152403281f0992b32546618e030cd637e2661c6710cda385264acd731af219a46c04c4186920d2c3ee4bfd8ade1a220c1c1831a320f4c6204855a6ae05620c1c1831986215413c851d007e07243c187cf17fa34240c18cc3007e1474689838d06bd2ff664a8d1f1a3a14f41d08bfca82f17ec2014bfd8306330c42a827903221c04689844d282e0e1c02d8bfca82f00c428e839b19f5348e1f3916c9a3f060c661885504f2344c288803f073233ee39c81c8992b33ec2138c949a1f14c41b34cfb8306330c01d8cfb10aa09e48bd8183198600ec42a82790a3a0722682c68506193406334862699fb0cd44fd4cfb81b603646878cfd16e30d1c1a48a7381e2186c13b4a718b1216ba0c1cb71192a310442a86fb068e1bcc0c1818b046608b468f8d0502c233ec0a78a7314e2340415a82a71a461b5c67e86b9062629fa539cd051a3e215437d83470de629d41898cfd055e348c36b86b9151929c668288550df60d1c3798a7105ea2924189832f19fa505c52c4a719a0a215437d83470de60d245388313065e33f45399417855e1b5a5b8c8550df60d1c379834905720acc1568d231a0233f46828233045a347c36b8cfb0d720c4c5ae8ad705ea2dc2a0ac61104e12cce1968b32a8270c4c2c0921e8eff1d443bf541187360d7a52fca6114be0cbc537540f872e14c4a06c04d06d94ff637987010d214fc61c7853124454fb601f93b4a7d714f41c353e38c0e03742094b299042189a42ac34706924f8c6618b2919fa09c40b5937b0c22343c64a88551a454f96410878096534f8c661834927d64f946828349068e2ca41898cfb045e347c1ea8c40a7c74f941a38349280e33f49f193ed165208b4682831319f54f8ea038cfd27ca348c9f88c9527fa00f49f1860504b6502e3ce94098ece03f2a03c347069209c413784ef280b004c0e853e3a7c60a3467e53f19a460d1c1a4937b008a4fc467e81d10502148c6809403a7de0c1a9f2c349060a4f92a00c0fd0eca1e040e453ff8c0a189a9fec3470692035406c826f19f94fee28d860527f3189c423c8470f0a07229fbc34b01a217ec12853e5a7ca34049fac9af05ea27629f9c34906094fc66918349008a07442918d1d27de279c183866b1a014fbe37987010d114f9637983490e024f8c67e93ef19864fb4691828d0502325468091ef27ca0c1a9f7d3e319fa0d249f5c27d27d54fb69f18cfd069247b464a827f27d70c1468053e980864f9e29481d0a7c70d1c1a493e2a7cb148c34453e384e209bc9bd84ef0c22004c64a81d11a460a8466153e186920d2c9efc05903d14f7619c8858a7b70d0434c8778a7b34f6459a832f16594f66199833916cd4bf638d81a125f94c2e985913ca7af108422853358c324cd29eac6990d894f4e31886432441162e2c585aea67302bc99c531d902a1ee4268816d08d54a8e24786970e1e067c98e833d25454f461cc9222a79f01dc9e6d1a3038d45c60cb80eb22e14f2e0a086ad09094f2638f86390d194dde3879376a78f1c9c34653c5816202cc01453c389624f0639392b8a77f4b4c1ab53bd824e1a6418b53bb8cc20baa9dcc1a309a54bd624f92f4a76f1e143ba53b58a3a0d7a97ac33525e94ece8ac802904c20b9a9d8c5b70bb94ebe9d790c30cda44c29d7c6690ce2431a9d4c55315f528be51d8a1d08ae28ba9d2d3a527514eb622c89a8a56f155495b53ab823e11429d4ca19274f115451053a588b2114c51953a38262058288bcf3b07960f5488b40eb81de03ac0cb53a188aa268a9cfd11307963d2a551c49909361234551539d882e11229cdc499093626aa9ccc3f108054e5e0868160a72b0e9c2bc5393868e04d40cb5347826a0c9a89dd13b268d49ee93d8622a72309e49bd9138a71f1ec43de52d1834a4b42978c69b25e14e3609a922aa687127c2d0870d033e4c748e392eca647066c386809d264515ee3bc93428af315e4275857aa393066c3ad876d23914e2e04e819b263a45768ae80c8a71304d49a7538784360c9a3afc75f01914e1620b844ca707149432541df8096077a9c0c19f26394dfe34b86c48f6b1ed40ac4aa58932127c552407d808201f29bec7e510254dee072826ea6f3047c2275377899e4a8e95186c2a5db1c3c976448386ba0d6c2415375803604429b9c73f0fd11ed63b687b4a5eb049c34c92f502b5471e40986e3238d1dae24e876aa6e31d9c3c8536f882e460a9b6c7310f954dae3558223064d4cde1a39336a6d3491403d53679d3a40f40fa8feca6cb12c49125363826e129c0b353618e464af29a8c22126a14d7e268915d26414d76400880ea6b7090c174535986aa056c9abc76d0f854d5605480c8a64716849915353808a07429a8c26900514d3e10d9226a69b04c40998028a697) (q (ReplayFast.packedGroup 6 0x4c52971c06525c550de39286908d271c84349543581b2181414680fd23ef47dc12e54318732143c33881fb0ac134062868d00a85b14fc7035415847a47423d8c7b1062d502629e8384a7eb0b4413753ab88264a0e004836ca44713dc0f752118536053c8bed17d039146462c483c0a31b188c2d0855aa2f716541e14e15a65e44f2707c531072e4642703c2d103dd077e29981de9bf314c41cb85609bdf0fec1c24de785a209ca6e7c6f50dda36f632286d698ef198c9d54c6b89da13ac1f38385186b00641e04775844204f419041db81ba0a0c12e87750391020e61d8847007e14740ed8c4d186a316414480d903921dec3c187850f361d9c07f8153010631dc12e84250c0e31aa6dac0d901f9076e0ed851d007e313461a8c59191203640e486050ef61e0c3c0879b0ece3576410825d107232fe19a8628993314745b0c03f0391076e0ed8c99054235723bac79b0ef510561e48c8284af06749ac41db85160a2465f41d981ba181c20a4083862632d462380d906920d2c0a98335065a31dc1e48c830da62d8458a8257030606cc1a3834b03b607643ba872d0afa020c1154d9b80160972428c7c510a12dfe5bf8b83092229fa6abc71706ad1cf639e87d0908f211c6ab8c3a9b031cb43b04d6b874215c26abd4071b6a366c6c08d6b16e230d413c8c6b01b600f462c8d57281221126dacc891b530d1c1a48611055e09c26cdc233190536061a38349055a4dea6b5c519108e32241a383490c2209c41578c3a908f14744234d6789ee13bc2bb484f86be4aa42094847908e30d46b3884e97e703545f94d67830600fc0f98295038e1e0c3b38b71046231aa427c847186a060c01f8b71036631ac6298d6b19120a846b3884e9ad70d1c1a48611055609c26b3c0db22f5355e301918c9a67093c2ba484786920d1c9bd8279007e211c1a4834726f60aa413c8cd70bfe453c6448c530c4e19b46384d298b4248a2689c38b0aed33861a58250998f00cc01c8bec996b311ca148c64991f14c42af423181b603f20c1c183188208c2601c4fd04552fce06d834706922dc413b86111bdd1e4e6638b7119c113a68f3835e861300cc1af91e700e908c60c183091a6613a411893e11a1206ec1a4834b03d207ac94194370092006427584f50a5a344c6028c03196a47bc6478bf3185e00f43c94d13868e0d2c1a481eb09ea07a400c822b1a6613a49f08d09196a344c6ab8d291ac20c4c1d489fc9aaf0d243798701191e1a2418647938f2609e41a486051aae0c34333927e9aaf187c15f4793836e0d1c1a5822b056647b46b38d291b02358430283130f2635ac1e083db1a83209469bc72f233d1e4e2c187932421344e68493e1286e34cc6a08c8f0752344a699c4e927c234241a4834b03d207ac024852d196a0d246998033040a01dc3a5882b05f2488a699cbed04660f546144cb5871e0e74608479d8cd64fc2274c4e90466383a274c231045a34dc0da8d091b6a4f846128391009a0d241a5858103d207aca1b801909ea14b46ab83c91b9e0f041e183db06d61f54274860707a2379c2368e068463143c28c85151c2a383c647879d046234da647c1bb06920d2c15a92828f3b143c28c8e151a1236d49f08c25072200cc26f8d790f3a36f46ab8c8f1b351e766bc8c25068e0d2413c82af0572355c6cd8cb5062603644fd89eb04ba0bd43ce87492849323e13d8da886130c24287851d19dd0c260c18c8f061234cc9f08d091b6a30941c8804d007e0d241a581e903d650dc00c84f50a5a355c1a3834b045634dc0e48d9b0ef60c4c8b5872f24220dac6e783db0781352e27a85ae9a67060ca1a81830612323c67dc03f19f5335e1a383491653039413b43098612323c594834910c60c346654b299a12335c677838f0cce4f845fb94370066331c320835f19ea1f343028b289803190434543098612323c6848cd719de0e3c9f083a913b52af69fa8abc8613323c6008d331a960d2490c83091af1352e379870128061a2a699c6f30e0234cc3448d4a9b0f00fca1e81c69a970d241834d33807e1bcc380868b13ce4f846c38c2f0cd63012600cc010076323c6848d331b6a352c6c3c203038e1e0c3e7886a9a973424a184d339a660e3c1c8942c9a67187c93c8d4a98bf00ec0ff93ce9803323c6848c0100d2317c1c89415196a0644380844f075237e45a184390852379a62fc0690c3e352c6478d091b6a0e7462f8d331a12361c6d4c34706260ea45964c5fa852317c1e58da898033424a168c01286150b69f08c249803187c6a58d09068e0d241a5838f28760804a1681e903d64f8400c84f504560ea46008313165950ae27e864a991f09e46de942b198e50fc6659403285609e46de8cc72882323c1428cd0a8871cb43a6809ea883339c6848cd727c22fdc026803319de0e3c29894410f9210a43978ce108720db2a1fc27b19a150ae13c943f1a960a0c13e942d28555106684835f073643f2a15c03f1a12366c6c3838f06be50ac9f08c0aa85b4f841a4942d060a35e2a16c2031815352e6de8d091a96355ca16820327c2300aa16c03f285950fe13c8dbd0c3e0a2c14b8d4128070d24a01455da65e1572a1ec77d0e624fc2a0ac03f282950e601f9438a86f0d1c1a4834b286e07a2a1dc03f071e50e639c81c6a86f006c13b84f703d550960268076a82b080ca124dbd868e) (ReplayFast.packedGroup 6 0x4a0629885330a9a4fc4a529281250651562718c4aa89f016470352838cd2136c2729282a50319a426d84e507324a029f8c5310a66136c26384c527e236b4214860f295a108c1cc944d81aa4942a23c7430ec54fc626d839927e210ac94794aca84749c468353f1881a14c4299854d085e03d49e7cc19233d4a0e01f94b2a4ff35349388cfe9b5b131c2648d1124e236b290fc529055e4b3a5ffc4c7099230549388bfe9a07131c2648d6924e2340a8cfc4c7099251328c6d1630e8131a611782489897131c26494b6977b52645d1c72f25052dfe26384c928892bd63a587da931b012c9e7491993c611544ef48279832209a2eaccab28a6326a271cb7f0916306464086f10986131c37f8c39084e31bc4138c870a162464176898d18c62bd464694550d1231d4334843909c62f6c2ea915717452bd6a3f8918931b209c6438c810992131c9388c450a66142c2158c75191a511c3349455131a208c420918c931b14cc0d9850b131924666408827190e142c62b8919188a06cc29981fb08563234335945527e2208c4c6c777233e15fc625948b18d1246662b842718de122c64086f10986131c37f84c924e2318c8f6868b191a19ac48c8c75288e10e45de8bdb15ea0ea410280d1131a457e0d1915e923347b46469455190219ac26484c724e2318c4138c870a16138e298842718de131c63a94470872156c48c88230e5e1fac2718776a33f06d4285942296ff1be437882330db608cc60c8b7f18f6321c35e8c5c96ff329c60c80450df2130c0c2818d098a08b463d83271896059c62e8b7f0626314469dc0e5055a09d427781d0994f306461c4be1891a2f8260ccc1928960f546534cf38a6614c4a544ca79902143c6408c19197a30b4679927f1bda522c69d9483194e131426483bd0afa00e48cf81b5243d49fe0229483289e10a470085ff09de143c01c8e1d0cd249fc8cdc27903a130b660c8c81293a52ec1ea8cbd194e30b4a478dec994f131c26485330a62329a616cc2d0a2206c426284c9243e15f41de4c2d810a00dc28884c509921d343bd913d233646640fb8279185a348402092570186027c0a283bf297f0084088521fa2d61ddc90f86070c060c446ad8e131c39520e1c594831b760e4c700519d80964672a5dcc19293a522c1ea8d3aa9730164a2f549da8963062a4dc0e5022132fe1988cbea6db4db41af4dd9a93a1f2a60ccc1907aa37620eec533009607f40ee51998a224662653cdbb24e2348260cd49b194e30641e5823319bd30662158c1927eb0f2c6ef4c19806e320428893f518321f443c2919b29430a74a5053f599021be40c680e5085608cc11783272972144401b93f50f061f3c60ccc1919014fd601b8511227a466ca5d820103ee09e46c293f51a4d306626184c907960d7c60c838b297b034420254bb806e144489e919b040207dc13c829d04de35941688d06a9730f2c66f54b78a6614c4a5accc524e2336aa59c39924fd30664358c18a4db069438e8357237e49b2a58c0d10751329e1e58ca6a95f058425b54ad898e13242998531192e49c465153aba75619ac3348d74a75738143388d84a6e74dcc1f144e389ce138c9d554ab8a1e0e741018560a61302a40d19309019552a626384c91a2e49c46d854a79a0e49c46c554a5898e132469392711b81513e26384c5289d528e07282748c47143c26384c506ba47a407384230bfe13bc31186270d7609e49a98cd529430a2c6a4549fa56617728cdc51123355276398855aa9370f4c1e58dcc9c27184407282b104e937661e58dd89ba74aa40ec4c8199020f2c6408dd32896384a40dc84d1035526639787eb0826104427283ad06cd525e028853706d51cce3f78732a92b496c33c549387465112a48c05b23e51cd639a87cca91f131c26284c9077e0ef4010948d89fa108a3a9c7530eca03e2a45c4c50992024c2ca83c4a913184413a5487815602b43965485898e1314a295483898e13142648381070613d400c83c4a90318e4187547f8a5247baa3ec2eb061551ee32386d8a8f303f4a3bd2770c514cce0579332a8eb067ca39d46309a151c690380f8a8df1174a36c7f70f9551ae3a18072a487036c30192429c270f5470954698e3616dc0d09467a5920d5aa32c719253a518e95985dea8bb1c6c1a852c9a5921f029eec1a50e3a1a5c247833927ba510698986c2904f5174413944b288210ac63d546180b20104a2fc0d100f5209ea2e8c751902511c28786f10dfe3234344866928be09e4a2a927f007e30fc4138c5ca8ab131c26285ff0c0631bca27c0e70845209e13c94470a1e51541568c5718a2513c30293f10c4e2084413545f93ce317414e8c3f0a4f149c9a9545d9872320401e94470a1e0d7c3e8878518ba08cc61f829b16c1516e1688304a8b3039490b545785ce218aa2ac27905660ad41538c39191a314401e8d5d8c0a03641af87c90fa21f343cd87691ab9514e1ae91e8a8a3149c967544f840208cc61f544d98c649c4622544b898a1324a24c5890779511e26384c907160e741c78bf118c6511602d8382a7e3143c26384c927e2318c9388c450a6615841c5839d0706016c5f85441878e50fe1e98c68a6b31c8c25992b8a61b127c04e819b0e1a0cec9869358a87b1ab40a0832699fb0cec67e543b89b60d7a002c519108221143cd87cf000a0d7a98ac7110d2e)))) (q (q (ReplayFast.packedGroup 6 0x52ce0d287c6a95b0fb40328384a94f39541c88ff4a93b039413947c78e3a4cac3e354998cd644a2a4ac4b1081152460758422a90f52542695483874a016ca04547f874e01faa32c1350649206e40d8678a89f204c41b85d6a8630c4c845542387923c82a0ac3d507923b8a8c6c3cb1e5536066c080fea237446c1e58f5283bb00cc1ce804b03ba463403a53f1834e05829f0c60524014f5e30280d904b9076e30381daa547196c9514d878a1e361a62fc29518bd44ee030913aa5f71c6c97d476b86661daa8d6d3e1235936ee29c8dba838f14440e353d1806e44f21b2c50f06c91a4e1a38692a67714cca185307815e4cea097c12f260d4c860d09320a52f068c94b51c3868a470a0efc1fd03bd4f3e32d93d6a77b0cd49de52e9833a4ba29b1c1a926c508a635582288f8f1c743e353a781ea138a9bcc0850b0208529b6c51928214c2e23683c2a5471414281915b00520de422752818cc64de293fc5390a761c1a8f9c53f282945e62559178a3d31944167519f843650f28bcc41722af04dc24250d780c60e0a6fbc58d078936ee2c2851f0a0d348602f81969a370c0c0f54d17830607dc0f98d7898eb4cd413a48ab899202d40cb48a9915222ac2834c57833a06844954beb834a28ea5f4c3d10792435a50cc32b065a29aa152c255054926462e28506931f1c748ab43e5815216dc1f248a3812211d41e1484f8e3e1a22413c6410d1d20962db94648dcb067c0ad466f85420a346644365871e4a52027c54d009e306463a83650a9a013c653842909c630642878bff071e31446378c3f0c0e037421c803f109d12e63f58412887f10e49f143658a9a013c6538bff071e138c60c8623229e0b4463a850f0a6230fc62b803f040219c49b693d0809f013c1b243dd855609ca1b2c3650a1e2ffc1c783dd1aaa0364928827905124fa467543dd86ca2ffc1c7850f290a487c6f28ceb01b6494414d8d9686db036c06c8d50809f188c1b2805900d22ffc1c7850f007a0d7c3e687f90fa21da43e4872f01a20db421c804f08c619c41ee854f104e10fc6728d5101b20a24928443f904e153c45180d5177a49421eecd7100f6004c451404f8c4600f45ff838f0a1e0d7c3e8876906ca10e41ee843d08aa013a1eec10101f209e406a80d927d2228c6a88ce50c2209cc14a82d11ae1013e5ff838f0a1e00f41af87cb0e6214c42ad871906ca1f243978623098a067c21f8175009e20941ee80a90972127424889910c72263a25cc4d10cde20343ff8466887f067c03484b9087e134440688130ffe1d64065866f025211a4372873a8cdf131449f443f81ea122c217843f11450db65ff853106da118422e8009009e19bc07c819f0936131c26888130eb2032c49e48a3898e13143afc60f084510fe00994b886cb2ffc1b0854d07520e3c287803d06be1f443a587690f92188c37884c3098e1bfc26284c91432286c50b8a1d1146345c68d836501aa036c06c8de51aa24e9c30886910c82379a1b2c365097203e4a43872d033e04a41d98be917d630846f28073087e025c3af4be9897210f421c8be922f2119a68dc4c3143a131450d84c7143200f41af87d10ed2187c212860f084637dc06a93a724a203e431c92a31445345e07a84c7098a122c248842f01f2183c06a84229a2318443254d0d8c2209d467fc22d064d311629482b503a1209e1558826977b2ef4664829b1a912ef6144828519a9209e37c818d0c220b441398271003636ea311cd1717fe0e4c26384c50a9a3114686850f104e0d748f48cff177a0d7c3e688210c46329c68c8d27084a0f1c68d4623884e10a468d8d27233e188a5dec03d007e138c66248279a222ffc21c850f0a9a311468683930a620f246908bbd0f920d7c01e8826988b512c69083d51889467e69386691a2d36ee0f48cf3847a0c9a3ecc7d90f0530b6017942497ff30b45ff886b0fa21da42a691f32422138c679802f01f247cc908854d09c636ec0a7919ea423131c26494b4a3e730b45ff8d0b806221ac68587d099e7036c06c8cf31b5a186c93f5199806246626ddc4c70992529a685c785233130b65bf8d8b16fe342c66d8c2d233d342e5bf8d0b1897034491d4c2d989613dc2a68511185a33cc6d5c03b242133ce26384c501aa036c2118dac96ff0e8c5bf4c4ba922467c1e583d51b56512c6dd454f856a4fa2298c54d0a5a14cc298854f17fe52449e785330a62153c5ff928104f214b46858cf318964b3c9f484ef294a0a641468d0328fe49fa679c289052a49fca278d028a9f4a0413c85310a6614b42a6806919e60e7c98582030a9e312c9f891f31a160ea48e8824d143d4fc627180f5098e1314007801b03a213bc294842308654c2e94085310a664fc493f942326160a14683542399e60e7c2a684c9098e49c403483a9136d4fc6679839f00d24a0413c85310a6614b437884c70dfe13242a694231a061a449f88671144252943089483291749c41d4548383261bfc68582e923e6006c139542399e614c429986f10dfe1534a1194a50d1219a44e15423a61614cc2988611284603d40c2818d233e05840a78992a84714cc298928104f214b426384c9284651fe685945585a209cc00d8e06a61715342718c4b006221ac26d930aa4ff131c264927ea7e34a042a6829705325152940c5310a664a04a5441c78406071a941c01b03dd) (ReplayFast.packedGroup 6 0x577671081f71c61576e77581fd1db1576680a81fd1f791ce664c851d007e1ce2aebc5192039575680181fd1f6d561e7e081fd20354f8601993e0a05b0ea41fb95869ccf0b1416882c29cbf00c403991a30391391e7df8e5f1cb2391c0fd8e4a9cbf397c10081f31ccd397e72f8e8a9f7f40b410281f903fe3efa816d02d1f6607f47ee502d840607d481655d38a2a143c80d55d18a86474272fc1f71cbd573e01992009b7b16b46de41dd83fa0772ae6c00924a1361e3358d86ab97572c74d8e4d03ee3982ae5d5cb1fd607f47da55cb83ea080c81d55c9943a263c50355c78a72571628f8574ab873a1c7ec81f52051570656e8a53065a2b52a39c71928e556fe81490b703fa3a1aadec9bf08b2270aaddc63b109d56e637786fd2b4d410e026804b2085568601e92008c8b19142955547ab42551aadbc71928c54b2638d92c925b1551eaa38a0eab6b069450e48af834a22baab4d569116956ce38d8356ab631c6c2ee54e58dee1bbca7255afa1fa4ace95985daa6574cac8de55ad87223cc2968c10d05894aee38c92baa37f069438e84d3237e4b422ecc71b0bb156ae37786fd2b5318ec34555a78c761a32ad2d2c525ad568e1ac83a8ab43551c0ce89a4ab3f567c197833b14f1567e5c1832d154d56760788432ab37086c9a341598d32049c0ac554f8436099c92e46c58d2e04a424b846882b305643624b898276553a53ecb89065e0cec53e4b89955a0cb45c455998a4a3442acbc49909a156564a689808f6f16341f483bc8f631ec48f446e98e0a1c0c2c7822b2a82022c0cb43418682194417982550dd21eb43db9593a3d256460b98316a3b312a436a51178346476279dcf3b07a6445a8ecc09d09364762ac7c981067a2592ac6c10d02d125364a6894f066a25ba3d8c7b10f49562e2d093d4ab1312bc36c55878a82173aac2c33106662a32849d09d0792424aac1c76910552536197833b129951ee37b86ef095e51eaac0c5850b5d55fe2478a84aafb3df483182891fa155ee0d284d2aaf30c8c59855778b5a141aabac82f0d7d4a2638e9288a90f1c543278455290d55ce498893705fa25121b7c05106dd5066a0c8944aae355c419c833b129555c64a9833712d90dfe1bf8066a2030e4488054bb833a0cdca5d556f81ce10b2ab6d1c11c2610baab5c10302c155a645082f7112d559e850838f216d55961e383d31e79558e1988b66aac3097c3ba555f8c66098c15e555d84420252aadd0c307aa3c62aacd4892aaf4704219555389522832aa0c08f2a812f865f09552aaab2a1c5b5833517552de61968b78aaa72a945f24be1954a2f8286acf2507964352aa8c32f14ed28c651f8a3908aa28c2aa7c41f091155362d092ecaa9718441395531aa622cfc5b683311511552638a8717175152ee38b94ba816702cc03351a7809a00c48d35041809a012c8205547834a067c4ce554587320e6c74d5543a1ca0e7474b55418b1e08aaa9fd281145d54f62a08380aa7702cc08d8066aa6713aca995539850a419aa9bcbaf15120cd45b65535a13e3df41469062aa532764a7bc99d067a28529d2ca8d09222e9a517d3a5145d29fe3199248924f5414a7b490b86560cdc19c8a7e92131844a94490392162424a9a84551205242e4858926aa6b1164484521da43a15041d4490b9236114c4854909922a115c484550b8a3e542aa99c4ed0b9d2c1e19b83391559296e52d833b160d54c6a988a6d065a2cc2a98c337065629eaa97c33706722aaaa96c58d078154ae308920ca457097c915818705cd54a6a818432aa4f047ca8182eaaa4b0e7471655238cd6448aa90c69716f951961339464aa0f12aca83551f8c8e1b5aa8ec1bf05d5546e3f387c2a95b1504a5655138a7215d2400c4f709fa173a097c4c1025e1a6c40054e58c8e53928dcc7050dee1c0c37e85bf237206f40df9512aa330b9c172811b23a1544ea8982eaaa2f10642265515830e0202a89c187065154461b88448aa1f097c192481f837606fc17248019002207aa86c5390ae51ed69de8335024e1ed2a85c5390ae1469601891a5233126462e48990aa13187c219518d84ce0c9286dd18d21b5541e20e9156aa0b0d741ac8448aa0706fc1ae861b0a0d540613182e6a9ff460c18254fd871253ee03182eaa9f30e447fc54f7a2b6113aa7ac419230553ce38794f2a513069419b9288a9e7126426654f1825e4c1e3f193068edf1a5c09486c302b31dbc0ac52e7895a4b9aa77c25f231d53b608f82eaa9d71bbc37e8688a4bf497c26854e984be0b0aa73c17d0909539625a86d8a9c712bc21a54e184be48ac0c382eaa513126c94454df8e3a4a229e6c71909a543f638c84cc9d4343f47504071a79a01c2a6ec319032d536e324852aa9b303b40cb54d7a15e3c6c1e48f10a9ab1acc3bc4537879643da1b7c53706dd104e06d8412a9a700c48cc8397009a4692a68c11f05d14de68b59378a99f3af41c89104a99b4464a65c3cb1ea153260ce833b10b11ef640087bca98f531c75a838d1d49531e1c8839b21fd531601d913c9b7b1bdc3778dbc8ed71c3c3b554c380c207ba802d1c105d53bb677683cb2009530603291d0a96b0184a5a54bb86a6214433c4ea19d423acaa5ccea7071e3afa3e3cafb0f8e2b7a4b4d2dd12d119de38586210ced52de02c805705d552d616b81eea94f529c1cd838d1c9d)) (q (ReplayFast.packedGroup 6 0x129c0b256998cae1122b4bc5fb0d215a5631e862f0a0d5a4e0d38166ad2314f41c0413b827e04eab47c2af06495a36352967d090d27c650682f713e15a2e29285aead130504356832486ab21843e28354a3d7195c8f5568790a219d2b3ec35b0a4a59f2307d64b0c1e182c0c8844c827704ec01453578b86544a1a9d35706a5008e0118506ad0b062424452ff82824bfa352c6a50d52141ab36c5192cd95a0e11e94c0ad03092ca60567f8b0e1624240567d8b12141ab3dc2331879212601b88488113130425e80890b060ed2b3cc00b013d59de3929644aceb1c9cb22567386be51b422d5671884e31b2b37c4271bc54aa6954835eacdb0d7c954966b8c0612f425f840eacd312fc25d845d2cc61fac3fa4d0f898212fc68756678466386ab32c7f908b9598e25e84bf01b61042b30c04d06d1597e13c873884b7181c12d4075805a01d2b06c0af2c19537e0d294deacbb18b431b8990acb70d2432c8706a2f7024c8bd5137888a22aa2b4c0652cb9158e2b485630a0d07c689b81f0a9f3596c1ce94f8acbb15241c2565b9cb20e3c727565980de24c2b2bc65f089d595699a8270a7f3146c9fc4e799cf20e3473b5653893e124c53456518c2e184c383564f8cb61c1c30b8450ac9b14fc0f7564b8c1a182c38352ab8206042405d4d75815e4aaa6b9cd751ae6065a995c71d2655592628f8570a657069499556478caa194c28355778b5255da9dfc1a1277d591632b8688ac87122c4c756418ade50da9dfd3bf019558fe2b3963ea7731c649dc43b987720fc2b1fc56d23a519ce38993b91022204c42688370ce658f637385de8047008c1e1563b8c5a213ab1cc349061a218c68b8ccaac6f11140318386ac6b195c22754778a3220e43029476ac670e04a9e96318a8a1c1ab17c0af0f2958b693f8570ac434f64b105101a2023adab15c72709b158a62a98acaac4f06ec124531fa63e0baa3afc4350ebe10bab12c05f0705588e0d08354ac432e541958b728f2b16e42ee8795047558362de93392c1a08eab0fc5b725ad58762db8100ac371554a345619830206249f8956b02124f123d8c591077905be0b7816d0f6156463df87bb0f4e1ebcac882ceac2f1bac37a868cac2b18e42b5c4b50db915962b2856b23a5401608f92812306530480256138c8e1b72b08c639109d583e2b4856323a558363f38796a5ef013c64041018e364bdc1a840fb8202000c07d43a58a7a0e942ba560b8a3e13d42c391f10ae551d638c94748baf0eb42db870d0b42124c34b85d710761ee43f3846b2c1305d41f15607865e2922b02cad3149a0cb456c560385ea27ca5b4ca8316d20cd45cf559f94962b8c19a8ad095570cbc5555555ab3e55525e4c7190e1e2eba5c7cbc9171e0cec54855d38aae176aa08c02f282144ee074913aa467088491955a38a3a574aa8bc65b2a2d54ae157952aaa931c4caa45459855a516253fc69d14fd542e2f1950aaa031974a8053018b7a4c029b6c03326d9071e01881c6aa0f1a94a8354658d4e5192973c6a125cd534633194d0a9831524a6053cf82324f3a8b8c35922e14dce2609372a68b0d2c9a2521dab464872adbd5b72799571e2f195c6abdb12a41de55d99e8e0f2c88755d188aa22a2ae4c4710285082610495bd8f161efaa93d527230550d61899434aa9f553c91055bb8a72173aa8fc3712501007e068801ea7cb070c9f2862aa93f061c242447b812211ec0a14fe59fca3b7a93ed0f3207e07dc7f750fd8a3200f493e862aa09356f44db401f849e007a816c3011475007ea3d801e9ccb0674a7247c78e32527c87e45439cca576410181f52091007e37b86ef2a3e40b43e395c72b76100c2e68543003e57aa2a1c5ad2bd6173437e81bb2ba2150c4c880612a0156ee37e902d2b8e56ec18682ed0dee1bbc32386d9091657b4ae49281145e3a82b00c233058940b681686f70dde547a2a1c54303d540b6125902d0b0a1bf4add85392c01578e81b8e9703ea3f9aad5d0271d0207d47e8502d8b0a40b295ac719256a1772a70c2330dad1f1e37b86ef2a3e1f1ca7095c72b5657b44db95bd1d4156e64e1845513755396af195b2a9c316143e395b9205b16b4a86824b20591f1e37b86ef2a3e538437e95c72b765384117859905da16c4186926d29ca1f1a936c25f24b91f1eaa389b72b7a1f1c93695c109364aec52a54e18dee1bbca70853923961b5c2c2824b2c030fdc2e755ff821e011aa27c719289e1342a70c6f70dde547c37e95bb0496161438286f70e061bbc1fb85cf245e539432385990dee1bbc36c848b05da16c437e830d29c22704afe8add14a6570497c55fd931e26d2936c7c72b824aec9368adeabf700e490055f98a7257de2918574abeb2b644c78ae89c4338c40fd8e209cd357d475e81fb1cd157d610281f9209557ce291950cabe357cc7ef95f11cb557ceaf995f103e639a2af9ce8d03ea40baaf8c1ff03f23f02af7ceb31cc607dc72a5587ab0e412c80d81f51d79561eac38e5b03ee39a2ac3c2032b0d57b61f68402abd708cc72355e18a820fb42e75543aa8a550a96bd5e325ad1f1eaf087c6abd338a41c78e30abcf0e741c89106abcb15642ab8a3eabc74b14ad84fe587963f9293ad27523215786af092bb14a5578695d92f915b939967328e5703ee3ae2aefceeb03ea3bd2818c1ff03ea40c27e1c1f91f85) (q (ReplayFast.packedGroup 6 0x196417255d9845a41729dbc135064115fe865838f21c906c60d885170afe4edc0e4539f8bea16ba599d6cd166548e691c939e9e733ce4aec55a788565a4a91cc3c92b4d0f8e91c80d107c548e691c83e29e730f1c1e98f38ab4f0f5479c43e387c613c427c83592b4e4594750569d84be0b9417186f52d395a7e88883c92249569e1f188a4aaf7009c00b81109c5b13c400b81d091bf0a5ca1c48778a3a44f243ac71f2b4d0f8e4508e2d10ee0ffc1f98359075215341f1886f28d2229a1f1c359075238b438d887707fe0fcc2a688a70b6e177c41d875b0fce237c1f18875034202a4b6e80c887c70d6c0ff886f2af60684054823301925a7c1f1557b86b63ffe7ff83cb1dcd38b61ac83a90bf622ca46fc35b1d520f2c716487786b20ea42fd88b311621c6443b957b114121de38c8359075215342fd88130eb220dc2ef85db0b6216e42db887707ee092c46f487786b20d6c20496d507e221dc05081a307aa0322b76c6f50dad457624694f0919b068c8ae84d0918f16e495a48c39186231c4664ce799ce335ab75c75910261342b74c2d903dd5b9e0d192b4abbf130445355dbabb6080caef56df8a0613c41ae842f2dbe10b2463c8c71251248e013801706ba10bc21686410221231e24889229187230c24b849d123d230e463848f11851f8e97287e310a55b9639492b898e3027463856e38bea3ceab70c25f05795b7e086864aadbb02a41e583d525ca47549d856db8cae5412b6cc75b018d5b5e19a93d4a2bf02748af56d58b9a0d641ad80bf07e15b4e0c08248890704dc24146df817e1b7ab68c25f062d3f3614e8fccad9f168495a4eeda82a3bb2b66c33b14bd2cce52f890b16655b2e1808a14ad935b2414e8cd6ad935b247b282871ead5b26142829f1f9d2cc65988b3f16b60cbca6f56c78da21b2c38356c593b611644f156c387ce4642b60c25f061d557609e955ca6fb0cbc9ea4dd587aa0f2c6ea4adb95664df456d56bf807e00e4771537da6fa4c02b5ec30529120baab5dc5250d115ae62c285870e0d50be28e942eaa4f198ca935585ab0a27eab5bc297051e43a2a6ec2dd29b95ad615b830eaa6f1bac30e4b878cb24f22555c71f0d2118fe31f852a94f754dc5558a7b06762e1a555c32d155550ae276942aad671bf437786908c6f18b431b8506ad63403c3359012a933526489256af942a0ccc4fd56ad883610caadcd5b9137d5aae2a2865707115aa625b846d08652e265c484b6ad4f0d641bb94f50a0d5996021807a816302d405883c088430d641bb8119089a108428354ed9fba19a47f054d3823e0e226cdc3131b36085aa1cc51d287150a6369968aa6bb195c2264469825211a296cc19f09221342969c49b2569493e0e28573216d483e92780fa9ef7198ca764df3809637ca304c60924e1380e29191ee9bfb08b41244df383f201da202c405049e100a6f0c59108e60f0a6e2c3e70ad136aeb3287d69b2702341f583be9aa711cc3d84d358bf615e267dc3e70709339e145829d05423dca66bccd705120a6c8394cd79f260a0c7bd4cada5a6031a64ac32d25b131c6093833502b511a60cf849123f24d742344bf38406534a53ad20f0c95297e52f890b2b0a29d2041d6a71bfa08cc04141db8a3e17b42d7408399ce020c6388bf31aa600fc28e8d9307960f4c6e28df3285234d418981db084e3782041cce717e6354c28e8cad010603646d54bf3868e0d245f98e03192a09e4150937b195932565b88bf3068e0d2464a937b086532565b88de117e6380c301803f0a3a5a9c6fe86f30e025aa466b82a909ee1a3467d93f90716498464a56a996e210cc5f9c8470a3a0d1c30f8e13195a2fcc6d5cdab1b255a9e1ea8c70a337148c8cd56a584aa418a99ec4c726795a8e99a82769a531c34694554f89de16ba6decdbd2a9d5a8621a930b0865111e12191d0819b111c1c440c7818e05c4066563d8e261efc3e0884d106e58f433c569f879e4e7ab4ec1870649095e3888129092e095ab13c48d075a11ae268935d08d54636353918cab171c34ac555d78096143c1ce8308a5674acc94e40538666014a12cc60506260962381c6f70e061bbc93f91caab2718ec34755918cb21a42a31c71928c64ee2a6cc4f509fa09d4a8c544785520c3a12dc0dd04b53836a9995809b9b16241e144518dea114263dc1bd037208d242cc5150a1e1464898484b8a1e575a3bfc03703921dfc04f47f78a3e1eb42d747b3860228423d6c4f509da15ca3d4c4fb09e615ca3d3c50109e616ba3cfc4ff09e216ba33bc1bd2c4d18268c191548a5f4a04a6094d086830d2408b94d9062f19641734315a69a0582179c3e729050b361a38349055209ba151c1a1128105deabb86d682e706d4042872c825b05cc6e6812d18f505ce1e58c7a82df03f4a238076825b512c1ea8e0c825714441019199265e37e2029c2f304aa194434c870b0c42564c3cf884b10ae0a9415186770cea1b0c360803b0362142c0b787b3277a0c5c18a817502e605dc095812d0b0247a41a087a90f5a14bc1668559040607dc07c87610ec61fdc24c845d0eee1cb4304843900a50b3601d913d0f061d9c07c416f8c421a64385825505e6564c328884b0cea1e7c151959102de21643d382cd03ee26d20b7c2f304aa05baac9c7a30f5e564ab4dd4c1017e15a29bbc49d033e4dda0b2c1370352) (ReplayFast.packedGroup 6 0x9cc216938d0c3e486409796db116a0d641ae812f0896044c63b8897112a226c12a91e90f4a1e84152832b114104be09796f7001a095c4918257001a0d7445882cf085a10bc323957a859f228445a88b71112115c45283fd07fe22cc986886e84af003412b88b126b25b7a12bd3c3116104be006835d085a187cb7b812f124618e43208483116e225445688a127ba0bec446412f88aa22d2029c33b04ad003628184f109fe13e409780532ba222d4167812f001a122c1ae88810c8210cc159888907be22dc450833b26210f7e00696170e3e5382167ce2d0019014e1ac95050dfa0d6c1ae844b031e0fc4b6d8c7702fe55a437a8187091204bc45a88ad114e1c5402993971112067c167812904a6589c192869b1135014eb6d88b506b20d7463b9505089655a40c386f52df204bc281802704e62254192889b04aa014c16787ab116d0bde201840b016b02d41f8412f916204bc25784b1001a140c01384f109fe13e400b82f7022249341ef920c85ef04bc28184f109fe13e417b83dfadb622a217bc12f001a0d7417b843305660d641ad96f718ee55a411994d685ef12bc006861f0c8254ac15a88b7114204bc251848b06b20d6c1ae87112dee31dca82844b2ad21bd40c3832529ae166421e88612df902b638893be801b003417b88b0801b003422988a5001a02b427884ff08ce16bc3d5800d015a13c427f84670b5e21543698453086e10ec24584a907be21bc04e88c705060a1c77743df87ee229c1ef88ac88cf00342fa80ac887b1afc34c869711e5100638d85de815b02b41ac835d087a0f2c7a184391e650bde097800c815b0f541e480ac825f0d641ad812f07f2100425884a305ee222445688a710de0d8c1d6809d1e5d0bde09783fd094610041fc89050f46240443e83ad013a02b2097c4b1095e128c3cf88b3111222dc45685a1087a0eb445396d507f62244991886e815b0d641ad835d1e5e10e479b40ab8b6e513a006d6f70876094c00683592a0a1bf41ad835d0896063c1f881870dea1224b7c83430c9a5b6c24588b5115a229c45987130b6e04bc192889a801b0d64b7b95050dfa0d6c1ae844b031e0fc40c386f509125be41a181130876122c17b80ab080222b4453886f03360d6c1d696bf025212f400688070e7e02a443740ab88765bdc17b83592a0a1bf41ad835d0896063c1f881870dea1224b7c834302265b6c2458732801b04a40db885308ce1b8c06e93e326e61fc405580ad00191cce0db835b116222d445688a72bbe1c540cf8129075a4b64b5f880d0ffe1cec23380ab015a037439993e285ef5bf41ac95050dfa0d6c1ae844b031e0fc40c386f509125be4b6d848b1162222445a88ad114e1c5425a83ad116e1a5c98e87c31142069417b83568f6b5b6c458845911691e8e25888be8d870f2c86e443b8a0613c427f84f90f4622a421d96fd0d8622d43da843b10aa2224440889511420ce445b4881821a190492647b588761eae25a8888887b0d641ad835d221610e487b443b887610f422b88a50f56215421e47ab8f5610ec21e84570f6a231c04e83ff10dd1ed619b88a08f5710ec21e86c388aa22c221ec7a32ded10ee3d1835b087610f425784a3123a244c36187ab121a0eb496e8f21122e027420088808f575b541fd83f911c2220499189168d870cec450443d90aa10ec25790c9114110ee3d1848b06b60d7421d843d122a244c0cf92ff095223c448e8699277a1c3c19a87b50f5e03d442b924d0c3e1b0a21ec43b06b20d7444284530f5610f446388e308723b8414e829b1e6a10ac76648e39dca0a7414d8f4508563b42463c35d118e10e439c8ee4918f0d6439c8ee08f57114c3d5814f0796231c39c835906b60d747f884391ff9231e1ad835d118e10e47fe8f9d053a10ac88648c786b20d6c7f88f95053a10ac87c47ab87961eaa442c35b06ba247c97f84a911ee24a419a88558f560f2c21e443b916241fc3d1848b033e228421d891b121a5b54470931106760cb448e88f10c721c7c35192490dae245c2cc88c688771e8c83f88a1110a10ec45396d5112110ee245843b10aa432445388e3016a21ba471c35906b60fc437e93c905da263a42ac48b262110f61ac835d1e3e10e4791443b88ca051405384b708a61c7419f819f025212f4245835d0c7210cc07a8855066e10ec39d880d25b110ee21d843d1fe5215642a9622910b1c740cf848b120624441fb96d5110a238c04e935ea1930cec45b507f8f46122c1ef88b08f570d641ad835d219210e486943df8252067c28184f109fe13e445483ad11421c74268846b101a1b8c3f087ff07be10e423347a3adb622d41ac835d18ee5b6ca82844b02fe55a40c7835b0dfa0fc40c386f50912140c01387ab115a229c167888902c24e5c215827320fe2252167c35906ba112ca82864d02265be416787a30f76067cb7d47ab8f5622c283fc3ad20fe41ac14e8fca8f5712bc3d596fd896222223d5d50506b20d74225864d18ee5b6cab481132df20b3c3d587b9031e0d6c37e83f1030e1bd4244848b115a22dc8ed88a6adf7355c45051db875a476ab7cc35906ba31dc44b54c98d2e1c44361486190c21f14a6456f78a0613c427f84f91151021e0438583042d5bd60cd87b4ade719649e34ff386b20d7439c8ff2ade307fca1c538fa71e4ef2b77c38d0e715b760c68706ad9b))))) (q (q (q (ReplayFast.packedGroup 6 0x348d84893801a474a448c00d22b1223e006915a805300340144507801a141a445c4930b6e16843868697004e217c35f48858cb24012441c91913cd21ee30b846f084521de00691770b265a52425d13728111e860c18cef03f6332a3cacef103ee3c623bcc18b2db9096e277825a8edf06841ab474d8e222292382c49323b51c0e388937c880316e42004259850e0962307c7050e051766263860e8af71a848ec4501807e21da259c3032da103362a280cc895b147442542a3834a0a8a1e6c6532c750d1638e8bc8859b039416640bb801a08dc00a80ba82b30cd40ac42cb833e497a12dc4f71211095624b876e841f0bf4a5d41d7840646920d7c1312ad500963d088bd113221ec4478015068a06fc0dc81bb037a0954256823525ce166401288d511b6234446c85b90e363dec16584bd0d36235c2bd88dc804b223c43d88bd095a4b9c12a80c3113212cc0a280150a0a06fc01281b9037606f40d7902120463ed47799033041e00dc04f874d0f36075c7bd82cb08461ea481a825b079a0a2414590391ece10ac93e41d7835e06e40de82350b32095400a88eb11da1c6c3ca81710a0106be45e84ad096606e47f2801503ae21ec45e81b9037a08d42cc888f095a4b9c12a80c3113212cc0a28505037e00940d781bb03e607dc2ec8f7b0596108c3d4889121be415479480dd041e00dca2145d9802a23ac47685b90bb10b2e43d888f037e06ec32c82eb096a453212ac899002a0b2c10788bd018612cc43d8145111e06fc0dc81bb09f61de40ea90231f6a3bcc12a877f0a22146c81d91cd207d1de60dc81bd046a166416384b3002a235446d85b902020bbc4418884859722f444c84b310f6223c00a8345037e06ec0de9021209e34bc0ea82cb0592235446d945d095a16e438d87bb25ce1de434d88d88af7193c2bd44b3917221ec0df81bd111e49740dc824f046a222c45784ad25ce140447c88ff12420cac47388830966506c49244b3911e21ec259958c8a0306e40de8235113e00542dc859929ca0bec4418892895b0034447887b0a0a13cc28084fb2296008c2569692915f21ec4479359115d220e43d888f037e06e40dd82ed057a1b4c441914d05c522660df81bd111e497444c487b802a08dc45b888f26c221ea45ec015046e0942443c723264d21ee43d88c311f921ee3d088c7037e06f4447925d037221ec45e82350b32221c00a832d117e23e2469c7c30eb64c82463c8c711a6230e4478c7b0b3216ac46148c791a606e40de8235111e16642d58895118d22f60d2819f1179234e462888f002a06e40de82350b3216ac49285b925f223f2465c6592c21231e0d288c7002923263239480918f23242dc92d69187005445e88ff033e22fa460c28b27f522fe2dc92d291770cac17796a4915f22bc44f48b9802a08dc45bc7a104a122d62fa825091670434187488f837a06e411a84f30a024e7a00ac88f04960052458c1f91f7522862fd8572910b233c17a88e491070bb40df81b9057a18ec431487f8c721a3a00ac015111e2284204824d111d21ee462832d11e921e681790c303ee3f7a2ecc5d9258a5172439c1a5256921c60d095b281431904182401d860215543aa4015911e093412588a1037e13cc28081bb037a31ec2cc85af24ba4d6400a801d014221c446488bd117206842db94e505da0c0417a88cb2d9a22ea050c09d110621ec43c85b7065a4be200ec87f013a230200ac1bf037a13cc28085af24ba1664450801510fe243c46088fb014223ba00ac599037e06f427985010b5e49744398723037613ec4428015003a22c48e586d909b21bdcb6948b1837206ec456d5db2bba387a00ec4f30a0212bc2d74015803a005403d488589e614042d781bf037a49742cc801d002a01ec0df81b909e606ec27d8e470a9a15ccb6688ad110a23fc17a88ec910b176c41d883d0eb61f14442887b117a02a40cd80c8910b0bd444248ad837206ec454cef11dba07d4712487391b621cc46a88b911a6028619680a0914f063c1244677a7860c3a2d8c1a12c3d02860d092fd01424b5c2d88676914b0cbcb1148a1817e173433b47e3875a1f8a44dc48b2dc9225e35086d8912b126c9884891837e13cc27d906f20e217bc2b9488da07e3fbc0fa8e9e911306fc0de925c910b23a464a88ba9103171c124487d8e2a1a3c32c830490df00346de46278b9a54b2002c605000a189a427c00d0c721bd4b1f884e90c307f41018fba90ab14cc28881f70ac1201601e880490a719542a54807807a036c402d47106bd1fc65a2898f16690d46388944106a11ed625b875e8f5712744c747a5801a1a9c35585628f470cd45a047a1837206f43cfc5f504691d5638d94668e7f147c2d7473b87220e3c74d47338a320d7a38ac72517f9140e741838f1d1513fe1c8839d214913e638f92bc89e31c7cad44483900a1d5443344818dee1b62233c39d20b110f62d087c68877196417443e38d4649221efd0ab1e2d0d7637a86d886b73d0488d4359a2de37e2167c7eb27c5095e0c783f0825f068c95040278fce1ee41d6960925bd005eaba880e801b0f8c013801706b20d6c1ae800d025e31dca82844b2db61bb437a817f09b212043da842d085e03d412b811104f2191c15c82b7118655a4152c7391fb5095e1ae800d025e10bcb6d810d2dbe04bcb6d835906ba31dc0068503004e) (ReplayFast.packedGroup 6 0x50ba337c66f1b2e19bc3b88bbd1a9206d466a858319fe132463894831b16317401b838d276a1f243978d2f1a0e326e02c942c98e319bc0da8cd5181e0e6c5de8d4919fe326c1688c709937508467f4c719b7650ba61fc031009607d403b4771836a33541508c1918b919be0da829d053e43740da829d177a332467f8ceb187e1f243978771198a14fc16892310cdd30fe28c84c926da2feca418cdb071a30fc61cc03906bd1dc60da829d19d6160c264866f2906336c1c68d2e8cdf0a740da8bfb0b060a7c6498bbd199233fc13c86f9031a31c49b687c90e5e19bc662873785a21f74679937a8cdf2fec1cd8d9a8b0706d41e28ce51be20a746c843c596a604b42068425084e19ba0dacbbd16a604b42c181b5084a52146af41b5836a2ef462884c509920f546ad94490796353a0dac58304f21be40c684c5099208b419381b50a460744008801304ea522427e8c8d078a4fd20dac6f9031a08b419385830ee2138c01a8c3919021cdc6f88d3f1866036c0da808517924b0c4354c3999fe09e42a7945107aa38723b8c6f9031a08b41938583191a1cde13c852921f1160e67f8ecd098e131464d94531872138c14f8c5d098a131c67f8ecd1936514c61c84e3053e364406d8603190214342988279006a08b469881b5010a160c3b887371792303ca2883d51b49160e26284c90b02160c6d294491b1d326e5de8d49053e326a61cc2790a4633fc0e8800f20424afc766903918720a7c6c88c0f18ba362c6e180db0a3201341af87c902e608b46984c3999fe3b3461c83d5046632f267fd0c904f233fc6c28d65053a0a7c6678c9d24d6138a3c7c78f06bd33fe8648bbd1a86064c37f90d325ee074c174914f206a43245de8d430c2209e437f819321a64bdc0e982e919fe09c2869d0d3206a43245de8d4304f245bc67fc6f9031a33fa8b7c52121f35014a444bbda19209e45de8287050a0a0c87c916f193a47b466750f9998233e487c93a6a2df45448adcb53025a3c862158ca6977b094c86482791e420a346b28bbd1b4e153c607802f22a2320497b81fd0096365c1cf807722b31d2c3e8886aa2a31a141875137872a3e7288dc3931f3924f64a0893d08aa2512790c2531e4144360079374a1f336147018cf89e4343246b28c9f21f23c8466a8e0309c543e68698c9ea193432488691ed21f209fc13d8c9ea1f309e486490f90a460744009910d0df206341168327291247b46a4829119354436864827921f2443414c829324d6327a886d0c921f209e49358cc10522369a87cd0c909c60a6414890f925ee369a87cc2ed0dfe064c0e982e90de21a448a850c985da40d486982ed21920bec17f86ff0de21a3450950df99ca10e490850c985da40d486990c921a6437c87c8cf90526335287cc29721ef50bc1c5838d1b9e370286fd0d321be0a5c1478da6a1bf03d486ecc19187d434e5a9842b02594326702829719d541fe93981eea0b319040e85055945e35ca827c28d24f140e601e803317e940d681a9039193a0a3c64f5039852a0a6c6b25035999e324c1488cd4a06733941188c92a043131c2649020887f1fac21f50218a7a0e227f9c0d128fd3e7621c8d2f283a4f8a7cac24f00fd3d162f785789e8319043464f37936e0bec5034f2f871a0e446104f2380820442790d4a11b4e0a0c6af4ed18a7e15d2766ce03274d38b62f792369bf31a1469a4dcf898e1324b484dc3981e0e446c54dbd807a483a6ddcd0703ea303a6cdcd2f1a42336a697c43923552ff601b93f88cdf1314263866f28a62ff46554d21898e132429e8d2099fb180c3028cfd19c934861d083809a2f131c2628d4f28a6370a67ed485199133be1469476992b0084211499b93362a52643c0d91abd31ee6d393ff1a9131c66cb8ceb053a38125fecdf105423392337c66f1982324c1458c9a8cdf19bc6af828919f12d4e1e3943f28962d4a5e4c04b009a2ffa5a9c3d107a6321a512c499131d1e8668b87a093375544540499199fa266c197899c925300449054925aa4e248ea609280924328a422a8a249083181428986b90b0218a4420891fa2d61e6c6cd4359a81e08141ac48f5a87a09da08cc8f50232112a48ec5210d0a344248dc49909262d4a48bc5b911d5245624c931092270a847b849118cae1a322efc7190bbd243e0cd849f18e1243637591b68e0b4c1c382490980c63482482c56d0ace141a481c71925b5240604e91c88d831c3431082fd0d824c4ca2e46ad82821ab4a87441d8c62107421648ff893247e243ec275227115be2b7887c91fb3fbc1468fc891f723a41118dcf0a0d23e620b93850952545247bc129033e11aa47ac4492502196c13948f38002002407e48f189f614fc29e80670051009e24985b7004d23be38685a126fd23b625184d902fe4e12475c4992d9d21de29f81bb10ed18de01780768a831504b18400d801a18da474c00d2aed239e006969491cb0034b464177801a05da011c00d00451a9600686a48277003409d4315801a0c52471c00d26992386006961891bb0034b1f48db801a583a46cc00d2c8d235e00692aa91ab003498148d1801a59722b2c00d0ac9158e0068562918f00349a848c3801a264245fc00d237122f60068dba917300349e948b7801a4f12457c00d2765229600692208b7f00342df4227801a089a42dc00d10b5227e00691f49133)) (q (ReplayFast.packedGroup 6 0x324c21282ab06da339486f903324a21d84287872f187d0b3e0b78b53025a109c15b8df119f210e45de418d832a071c5f8816f036a2d4c09685d52072063467c8425055633948198cc9059e1d820c6cb53025a1be4263818d181e109432382ab146a0c944ff8c2d065e282a616c1b51b22327c28e928e981f06d466084330a3a4944a428c868bab06d415b85d497e306d426184c71105175639c8cf8832706140e381b50986131c4418185181e0aa407a85d5032a05bc0da84c3021a064c5f88cc919aa0374019936d240214643e487cd0f361fac410825d27c632fc22a89a4832706540da803103263204298866904064cc20c9cc0f038e043415484c30c3e2d4c09686f903261bc437f84c5061a0bac29f8e2d19e5307611e8234981f542430f816f16a604b42139485058530266648a3319252fd627785728bab06540da84c7098a137c2ff86050c062fd42ea8c09289a108a604cbf52a11175626384c50ba92fd65a9812d084e0aa46a84bf196a604b467284271925160e01893f8838f199c0ca81c70d0a2f240ca816f036a33e467e95ce838f06540b786f10dfe1a245a9812d084a32040da81c719ca456c287928e8767130c2649416832b130c264838b073e505c6404185832a064c37884c3098e06140c686ff18120ecc1c58d73145e0e543488dcf1ad10ece1d9816f0b06333a5e4c1b50e71263610194388b0706d45a9812d0a3a4a3c6b88425290a2f246c243b38766327221fc03103ea26320e3c1b519024bdc2c181c687672d4c096816f199e06d421583b307630e2c39c416f887e326c0b783b107660e2c6c28b53025a109ca428c9d1793350c519c519209d10fe64d83b1181205bc0da819503261bc426184c7030a063437f868d1ae656e45e489e7087e340c6b481fd1466320221fc6ff19361bc40b783b10d1a06d44f38c0907660e2c21f4bc9993605bc1d884c7098606340ca8193030a35cc60483b3071606d49d58919190228cc6b4843f831a06540c981851ae635c46c2843300661ccc15687c9087e350a519c5230dfe1bc43468d85036a14f42b984330bde0ab41168d7f1a8635944208d2c876706540c986f10986131c0c2818d0dfe1a3482a43b18dfe326c378816f0d1a064c1d882e910c50ec664d816f07620ecc29186ff0de21a34209c5fb24b10ece37f86f10d1a320410293ab13850ec60b78c9b03261bc437f868d1842515c5f881b502de30cc33689e7030a06341568bf502c2303c0a789a882df2f246408b53025a109464d842b207231c40b78c0917ea30746868c2082df2f246408b53025a31c42159039084a326c0da8195032606140c684c5099205bc6b88d73193a036c07e92510ec2138426f85150fd6104c8bf8d7f087251246818d6f00960ec4396416f979232045a9812d18e210ac81c8185084a06d437c818d02de32ac6f283b31be636b46168c6f1b2205840a78997133a1904323968f060229f21d9cb53025a10940da84c3098a1d1c3a587650fa203eca0881450a2a12dc3698dec82df2f246408b53025a31c42159039036a0ecc02581f90e8232c406d816e8e8306d46f987410e8e1cbc3b28d2f0462348465143b399362d4c096842b20722f246408c71098e13241d98a331a1a1d043a58c970e5e1f44938835f1946136c21c940c876706d426284c9196252a406d9251009a03f427084df09b614543b08e010e5e1fac396944906d645fc1d98dc894672d4c096842b036a131c2648d0d192e49c465194250872349c4ef86411465349e2638301141534360da84c3098e1bfc26480db046249443b084df0fd645fc68689db13ba24644f393c92c8227a42eb89e49a1b064c37f8641055e515a5e4cc9b0a9a138c0278b53025a10946868bc9073a21ac0fe87d10e9618da686c03d036a302460e8c212676560c1184c9b8466064c64d86f90de2063437f8d270d120ad497b8c4503a6004c68683252d79343637c818d1a19349e0c98c9b0df2063437f8d27056a4bdc622830b03a6004c68682ea9a4f3b345a9812d0df21bc42618185031a131436b94ae9a0f49641754cff8a320e448274c9b99360ad47668b53025a1be437884c3030a06342628161046633ca638c38b1b9e31c264dc5231d9a2d4c09686f90de2130c0c2818d098a07440078013046608b40b0832719361a14679c6d7096d326e64d8cc5a5d6093492c4c9b8326131c37f84c519360c2c1758cbda8a610ca64dc1930dfe5224a3e4c719e5e30546d84bbd98662ef4a524c1587160e646408dcf0736305261fcd9b19012bd657a8d2e977b00c49da91e7187d160e8d18c3e8ac338542b041b596a604b42c18bbd036a31c414d8f2098e3160c5de92f7190206d40fb8d97078b0e64a1741b58b0631c45de8c8125ee06d41e284c7099233948ad8ceb007a0e64287835f0f921cbc697949319b531c62c181b516a604b46388c0f17f60a6c2158bf498e3160c0da8b53025a2ef4638842b1b2e33ac14d8ca698e32ef4640839f0b064bdc0fe8bc916a604b42158ca722b218da5dec58319fe1a1439bc279061d19be1cd942e8b0719bc0da8cf91b4e31c47028bbd1abe160c67f84c9007e43dc39b8c33290637041c693b50f921cbc6978c9b1a4d1cde33781b519f2369c638829b19822ef46af8cff04f21be40c681f50e6e349a638c29b18bb306464647718406) (q (ReplayFast.packedGroup 6 0xe447cb4d87873a0e3c71f44878cc21974283413b8d4a04ec2434d85846e00542e585c711ce53aa6bfc59106a535ce33e868306a535c672a839d201d35be1cf83931c5135a601081209acb1c1c8a94d5f804a224c69f4d4d9a9a357c879866d21c9357e335867121d1356e1f391e09aab0e341cc90ce9aa3533c1ce838f1d49119e6a884671cd935461c783911cdd3086610909c9a332364345473b8e7634626a7d5251e91353684f909b0cd2425a278cd3f0dea13c26a4c5472dd1350e0e981830e0e0b7c5cb8506984330848784d3f8c7634c638f86d69a5b1bd4375868a9a4f099401442278c3603c41134d218242065a68cd0cf073a3a4268bd09f05423df2686c2971b0d09b613685069a0723642634cfd8d9a27fa67cc013193933ce14c8fee99d750dc347852511b1339e072802881e706240c780f299835224138811719811b5644986d499cb5b144f34cdf8122065a66dc01f098d335604a8028999f088c2cb4c87990e29ca664c4f50455330621d82e90a7615c265fc27904e532c63fc845a9957239c0c24ca7994e114c4d28a3d0676283a653c9a314160cec51a4ca388a626da64fc31904693276383827299371bcc380868c992f17a4a89420984120d5a649ca5f2aaa2ccc24e8b40991f055452f4c8d8d4a121a18fc31f04551e961a387a506a5321e37094529903093c2bc4c7b827200a263ace970722432a638c091078531be28f8a7091fb339c47e8f5a98c70edc354968507e10e962f6851f0749317639184a509b131464528c3f81760922619c3e724e130b6030805d032d30867c890d11d3a30843a587d106c930860268205072e18da60cc50d22c130569dd81170845303e41c92070e6506561a58349032a060a604c08f032d2ffe34c833526ed2fee150873897e30f041df859109092f6e42d873e9793065c47184b89213195c348404f809e24225dec04f26d121de02788768a83013c2a04ba3809e59525cbc04f2d712dfe02796c696c7013ca6e4b53809e5a8a1a0c04f06812d2e027964e9687013c63a4b39809e58b2516c04f2ca127fe027964a93bf013cb1941f1809e07c24c6c04f2c15227e027965a90d3013c93f4741809e4822349c04f0d251c1e02793348dff013c8b846f9809e4e4a075c04f01d51bc602793448c47013c99b4607809e49122eac04f10d114c6027922e89c7013c8d644c9809e47c2263c04f113d131602791768987013c8dd44b9809e45ca071c04f01c50d4e0278706832f013c0cb41b5833a0cb41a992648327013cb289490830b2364346416f809e24241c2412d806e00d47ac404f809e04b41c584c9098e05bca228db1071e12e2096c04f02de06d40c283a71902143c0968de5251e138c5e48cea825b013c5a9812d084e064c65844b99fe632020c9cb53025a1094a428e05146635520c2d2af02dd013e0b78ff3030a013c21c8b53025a064c6538c19084e31ba0c9c185071a013c21c8193097232040da84c319f219a42ea44c3830a0e345e444b999022d4c096842525ee12e46724193990206140278439071a05bc5a9812d09c60d943e887cd0f961da441087310326130c21292f70a9e4cec6b844c389c600f49d38c81036a130c6f894851b6a357a261c50f036a19a4ad085ff086600f40da84c7098a521421180d501fe053c63d419396a604b46378425290a323468c8c50830b06146318b7f02dd06160c2816f16fe32041cc8bff0972064c66d44b9836a07dca1c419399022ffc1cc850f00720d7c3e58731267635a43e68821183205bc0da86f10dfe153c3448dc10cd234644f382a71a990616264816f074e130ca5e404f82de130c263838d032612e40278bbb074e130c1c684c70de21bfc6408185291e14c4344843317b603d43348c5c8a6332045a9853102590616640838d16a604b40c28531a5ee46ac39787c906ca3c820c2cc810de2130c26386ff0d12377c3348bda809f0e340c984b902de130c2638607030a320437c95b90a62337c0fb803f276a188c02787cd01a2495c2198ddf1042329c2068d191a2d14c6640853109c51be626484c5077e0064008945f02dd061626384c30c0e061451745318a1e14c41c681b506ca49445d187c88c0f0e340b781b50de2131c37f86070d1a1a441d386411685181e0da84c70c0e2ce41768b53131d064e0da8b530de2130c26386ff09922d2c5e881930c821a34176898f172d181e0b786f10dfe19047f986888973131c26283ad1459064e26184c70992064c5e842cf88a6277a0e3c4f709de15d20cacb6303aa2c620c9c4c7099224820c2c3a702df05bc0c98c2082df06540e3818502de07fc0da9438832b06140b781ff036a0654a1c416f82de2d4c09682cf192610ac0b78bfb19d606540c281b519f233f433695ce859f05bc5fd8ceb032a2d4c09680f5059e1094a428c0919f10b3e0b78bfb030a33ac1678c81005e03d40ca81b519ca40cc06d928f0e821d8426f90df0971175667e95a087670e744c642cf836a2d4c096850f073a4a3c6728425290a33e45198cc8830b0614167436d8efa1cc464742cf838e30840b78ceb00620b3c3c187cf27690b3e0da8c98838f30840e3839d190106160c28192838f0e2c1d9419383260e3460a419382de2f245fd418d8c0e09720c2c185032a064c0e38bf1031a0b3c0b781b516a604b481c8bc919f2) (ReplayFast.packedGroup 6 0x37666ec835e9dc73b8c1e383cb1dd13b8e77183d32001513633e8b9711cd03c621982c301e223d42114fd59faa0f2c76e544b84be0c8aa22c929008201ec46a9447296d50960bf81608f4b1c943d253b3872a509247bc49111ed210614388409a77043433b4315804a0c52271c6ed09c5303e01e8c0e97b7161c5ed48ef892623ba20ec4a9083921be444886e84b713f412d4c63808a34ea48ec6a7276517162e28c6287bb18441ee40cd85562472031c0630199510e01285068a63074c298544192165612a1fc0d110c121ce2db8872a56f1c4c95b4b6386922d8aa11c49b28e940163319004931b16144c648c7837e231a457c81f115d47d61868929004a010c91d91d923e9507614d829d1f0d09b609c826ca83750f4a29541794e6088ca8145bf804a16faa07ca7308654f3e21984350956108a9e2d3c5279e0ce419d8a6aa80b283c4f182fb137d2c3e587948716254fee173881f112140b681689bea1bb43740dd82e2a7eb4ccc53082ff15154f8e1de83bf09ea00648e853dd860227429e9c30114514f3e59e833d150d4f165538bab066e2d625eac4b708e210ca593cbdf17aa2c9ca788b82a2bb0b8c17481bf090d235640f88d4967728344fd8a0f138e45745044b2b96062cac59d8b3d22ba2cda9dfd10d08654ef6681800d193509b6012826d064d4ed6076819694f3264453c52c3a5862ba4a6f8ad8a767099c1914cf999f207429d5c025116d4e9e5268aef06762b629cfc3d51d194da69d3939e94f34da45024a1994f2286459e833116d5286650c8337165d29e65438a1914f14e9eacf833b065a2b5a9cfca592c0e292a9c9c26506414b4e9698322a71b0ce419b8aa6832b0654574537f896e109c352861c84db088c1368324a6fb11dc25b47a38f462caa87dc88f08993ac688f900d21f62fcc7584b73865a2dca867c1a70956059a2dfc5bf219d437e86f8a06a54b12649524b5f95b22c2c0ea8b5e9c573ab471583c91c653ab61ea83cb1d594dee047822aa6ef10bc075875e97bb2f7421a537594c62cd419d8b48a6e711bc2194e1998524db470c5369865a2f4a9afd32b26a3126424d8a8ca54b1c3c95294f2802f1c3c00b84d0a69b094c9de4dc19b820d4a271c1bb0dea121c271534591b23d243638352a67b02441df5337985a4742790c1371e414cd60ce8356a6670bec18089e6a663530472353278dee1b6a990c2d505854c4e081810900512186af78861208a07d480752bd80b2214a790c18b0ef204d47904e619cc207fc0fc8fb49cc339340f98e609d374af49898feb03fe3a6a989c201040a393295ed09b1fa2080c740503ba0763f447da81fb1fd540ee95e820103e640ea983c183181607d466853039fb242dc1018e86a5fb07fc0f98e62a5f3074c0f58531830614c2973d0d725cd4bdea60853d29f60e1a973d4c127760e02491c9231ef54b6e503830114414b666819260a5a7099c1358304a5872bbc574849d14994af681381f721354aae012816702d2010447152a39fd23a6410190eaa543061c04a8890a45f1264917527f864e04e464e8322a4fb0d244488029032e03b41755265861a09dc15d525f85864a1c13b524d9d12210e85e82031fb515762ae88429a43181c690524583aa35d2917c49f14a52d2e5a596570a0d3b0e01e8ec2a417482c17d82ff1425482e90589e6a443197c2a552118a0e36d632f8db4a41f4ccc562520b860227623cac7951db948261a38196a40f009400686d680e300c403851f585d20bac153830ea3e3038c0758432a3d313d41c451db85d25b0417551d991220c32728d5d51ca1474e1bc8028a3970d2428384870e0e5462492c3490cc624942c98352a05b40b450751c995b24cac57451bb87aa508a8b9c7250d121c048b951b995fe46fc57151738e4a1a24b3b9172a35b198c08f91aca36347849f851ad85d20a9c7bd4a33a1ea3e445199070a34b40f474e81fd21e1468e84e917f87aa3c328bbc3ad2c1945ce37a89dea2e314bc517516f935e26d48b0c2fd1385456e80782051ca94566aed8e1ea227391c3d0853103d52f7643d843297a726444d54b8180ce238a090c65702412c965ee8bd3170253c459250f79446281c4cf80531435437e22c8a12a1bb121c1734ca3937e328c4dd50d3890e0baa868c59107e1433e2cb850688434a8c21093cea1971aac3538904a03f21a48e546798e2619e26d6c5190a3a145480f432986521a9c6d650c98a4227fc325505593fe28b4219504f878e444a81cc6fd0dde1a3281ac53d2cad370e1a383530986370a819c7010322113a810c10700513cd637a8f349f2f3a341c890a69e9323643444f47893a55fa79ac597090d3cbe51f8a1f08b228e2790cb970d5d3b3e2a585069d9b27fc9c14d69803235a2752c9ff241939be02783869cdb30b40f44163834e058a0f8c53103e12fc65f88f3a9c7f121c1a94e299fc23f1c1468f589c3b57a41ce95ac9c0b2b64a598ae89c033ad41ce91249be31c7c44f4ded8a6207ba6f2c2d906a5377e0d6830d05ae065a08cc16b0231373e37a96bb1b93161c6e1c6a70a0d370699e865f0a0d36ee1e590029b6b0ddc2a54db18cd60d626d6c6ab0a0d369e1a5854123c9369679a83911c69366e7a386711e99365e9d794989b233c543348f189b1f0f2c7d04d8b9daa0f2476743858a820e126c3cd871c82)))) (q (q (ReplayFast.packedGroup 6 0x135c26a84a3172e050c16c8bbd005636141e58c6916f23b7a6c2cee91ffa3edc7e5911b1fe131a61e583ad1db63baa429c55b061e18fc32386490c6a09e4068807f07460c341c588c318d20fd44294d21871648c2634c0d100fe0e8c0128ff304a23b3c20448c38bea352ca3f82508c7f156c187827901a201fc1c5863f288a0fd42fa8853846a45b4918463f8ab60c3c068807f07460c3494092350c7e403c12d82c28c7f034403f83a30ab60c34940923517ba0c3c494863f0bd617f43afd32106a518feaed82508ab7034403f83a3004a3fcc2ad872707fa09446c2863f0cfa1904aea83052bba3c4411a463f81a201fc1fe82510e4e48d40128ff32aa259143448653201e596c117821f2a11156e068807f074648d47f9863f0cfa1a0c320862f0c7a0c142ad804124aa5944a5b8251291217ac26192bc8ab718fc32083051fe6034403f8929246a0e8c940875f04a217acaa783f5297a17d42e8863d0c5e199c1c58025046a3c44ab4960f0a5a4af418d802b1dca568c776855b29951d7e32083050c7a00941268d852bba5974aa786a50ebd18fe068807f074648d44948ff329d618fc182856f2502094420495db017e495c63488c28c7f3fcc068807f29d60e8c1c582790606030492a9257021a015c42981ad2c6a348412885f50e2a18fc11a8653247a48c639c8eec9a43034492a8055055201041818ff300fe5264a7583a3004a0934b2d8865081208bc10f86df0c7e236495e8d210c3903067f980d100fe5264a7583a3246a24a4918825107ea17f4b3b924920aa11c49e781ad2c32181c060523181a2093420495db017e1b7c32b939d2d4245ec918564fa2da08d2767c0bf1d9e08d2a22c30f061a03447f98251288a593c117852a847f08d411f8ecf847a3b3a69fc63b293234fab2ec25108121b7c1f48de11ae5596e06892351fe6010415b9257017653ac1245631848a0baa9d4cb930aaa2e4257ed3a915f9588619c833715290e1eb188386ac3310ccb0584b717aa5862a94caef067629329ecc98f2a512eae5b5833317552d269ec9621169129f69b48a7b0aaa29f2b2acd850491594603d8059246a02ec3428025114a35cc124859325795116128830d004a495ca22964f043e121a767c8a50492087c2438eceac9f48d449480250082495c154889101764c7a5b0cb970e7d156e2ad932f16c1592e020815f02ba2ef26b4cd6907813486075847b1a41591e5ce8b13174a53c45b7523189ea48c4440563f82aa1dfa5bccb6917a60cec5bc4a5d8b7216dc52e563b8552096a47ed6c911f958ce53e8a8aac63480c2a0562d8d9a1b1c71f5629ad16589e3958b96ac47282c22a8a12a84b061ca12561f82fe4e5a238c43508e210cab0cc4171a41583eab4822aac17190421a560985363262b03c6fd1e694a2e275928aa76b09d44008b42a5cb02bc9725291807a4a42074c0e9276957be6da8892abd33d540a98fbcabbf42d41e890b8979306ec16b8bc8ab231c9cac854fb861e0c1439390ab8cb21a224d8ca6914de29942eb8a6c8ed71dac4df42ef93620bbc4da468b8e021bcc3454163826e058a3b5c76b13253c46ab488e687bf42ac1ef83c71e21519ea3394fa82c712ac0b15567a14a559a3b5c9af13661dac4e24d8b9b16363e1ea8d8eabbb078c42945618a221582aedd48d28f9532e77483c9299557565cb9582aba335fc1de55ad95824cac5644b45968a4cac59a548d886610d4b50846d291956a6aa58611241303b4074920904e12d1e4f395a9158615545a355a98ab258a2238c4710845567e6bf83c2a39f473c90d93b0a29350a4369942aa1a310d42579451201d230e020807b00aa015c91a8f2324ae00941828d1f0cb252dc8a4863d0c5e230c95e90d11ae54526b1a852b29d61a2442983f1229210b430d8423076e540a178c2fb05e227b22c8c9c5067226d22c6c58d0b2213243d6559d8e3e1a2aac2c8990d1d560e31c968aaaff20044ff4d7f8b1a35faabdd42b2d1538560d3928690ab21542888e14aaef3cdc4ed516fa41645ba6f8cdf1060937b644f8decaaeb039c791556b81ca5672ab4c5930b1e35caaa8d4eb0e4e1a3ca4c889f0609553e68f8d72aa4b12d4216544d869219645cb4d4b89d6352a5a5c683289917862f08b4aaa2b314c1ea8d7ca14b0e641c690a4aa1f12c4ac64d198b5a3462a84c63f1e915416a54873ea8cf1564a338baca9f7519c56f51118796444298bc6e3262d53ce3938688a9c31c7c36c4e3f869238faa6ec2f513f1533e39c94ec879b0f3447454bdaa5a0f041df86a91ae552ee3938408a96716a424394af803e2dfa601c319180609da3d9c9c10f6628faa54c4f509da15d2761c0391d8552965c8932b1789528609a937aa9331bd43758688a92745ecb449426a923465ca4b4bf589ee2fd2a47c9b3065e2712a43cbdd09913c860d3816902c2062c5bf8f20a90b0aa421a548386762d9a95ec02500f64af4283547f804a59f4a3ec6df08114d1638f9344a8ef16dc5b45471a5b626daa33c5570aa62b82a2ec49d1481515e24388d4a8a313f4aa75235802648d2807c4350866128c2114ee59bb23ba41e58eeb1e520a6c7694edb8a1e3e7c1af83cb0f923b6c77287eb03b13ffe39c8ffea0031ce48074ee9a0063ba439c4dd98a1e37627cfcffd1f96143c6e9835e9dd3400c83d82891f3d) (q (ReplayFast.packedGroup 6 0x218ca3881cf1d420fe42b441cf849a070c431824f0bf6018c1fe8729236e073ca38916f2d3a55149b4855f895e584a0e7d0451c42218ca3896cf0a5e02744d184571351070e0318729236e17ec1fe824d2cee4654127837b15da2b644ab8ab5149a027438b88d30edd018e2fd824d039e018c0e1886328e24124750856907ce48e20e1d04522e2218a031c1cf049a17ec12783a907ea0d840e1916f10c614bc2af95b924721e643ae82ad00c51e66431916f2d3a29fc15791e12c3e0b8a3aec433057e2de4a29455fa08a40b443196cf0a5e068c49096c1015216f498087e90f321d7443381f90195070e2fd838b039e09342e895a303850ece215842917e1070e723916f10c609e4163852f2b7240040e1855f0a66398c1d98fba8387208c41591630f0a070c7dd81df1ca929fe8b7902d0c3e191c9b4939b247e27145258bff15a1073e2fd81cf232a59dc82447cb873a50ba1bdc39907363a2a0e7c5fb049a073c29796d4839f17ec1fa85fd075229fc1bd87cb09da14ac0e281cf2a2a59dcadc94d72d7e0f041de842d0866008425581108f970dec53f85fb07ea17f41d487cb26a654548ca84332cee56e4b5f94d68f9717ec1d494d71a4608d21bdc5fb07160dec2948e470f9650bc7ef8a7587a23f6a3e5ce470716174421587cb2ab50dee53f85fb0bfa17ac1d4837b14ea0ddcb3b95b92bbd29d60128db526a62d4c53a4db58bf6391c6e18db513fd370e012864b16a7224c36d437b94fe17ec1fa85fd0bd60ea41bd822d03a2545400889ff1d4a12a436483bf0a8216fa1bdc42b14fe17ec2fe85eb0752391c6e1864b21621b241bb837b16a63b6a6e1d0551b6b17645a9d5b9010529fe2fd83a907ea5b6c53f8b53085a17f4a8a96bf1e752d4e2fd838b0ba22d4c8f6950896a7191c53f85fb0bd65b6c6da83a906f217f40128e4716a6041c08782b1021a00a43ba936923452d4e31a8649004a10bc20d84431b86499253fc5fb2da629fc0e6852a94ff5b4c2fd85eb071609e4b6d8db507520de42fe802514fe072ca8a8b53020e043415680290eea427c4c88025112649225a9c02508660afc20d84431b862d4a53fd6d30bf617acb6d8db507520de42fe8025058a041c087810d00525b7432d951714fe4dfc0c88706adbb141c1128234ada710acb6956db8bf65b568ca96772b715b4e2fd838b0ba25426aad96770f95523ea4789b48f97553ca84835f0f961cc42af85332d7b5af477850b1846a42c4a6b56d1ad9a0bbab67c937060225129e9d3d314115b26111850696530af459482c4ad8f10642194abd8c820bbe17882ef15795b1608682df05755b069ee89c6a16309340129427247a370c32d95b9232926464c88bd3142a0cb450250ada15a19a485856bf882e110cae856bd87aa40baa6eca1529ba2712b5dc5930d5d2b9e57792dd15cd456e0f782488ad315a48ad56b9895e1b72b5bc64722dd5a96971969c9db74874b524ecf9db63b3ab52d60f07515a8e2db88eaad2b1bd432985bead1f0de4033568d8a7a39ba78cce251e32080c76e568586a621a42e75677aab64d7c9cf83d52cbb07f4817565ba4e2369c440565190d2141aae1c8b12b8556fe24382e8a2b753441c090d70a8a0ba2031c2e500c60b8a822d5bf22b6411473153038b9a59428adc1fb03f23aca822c20503f24112887c3c9221d2756981915b040227527face55072e3fd2b28c0bf049158ce9948506a6bf4d7c710ce21040a07e477a562183c6350ab0cce33040a3d42b07c3530a821992ae4c0190036572402755dd890e0b92aedd5190fb955460198072aa9f143c28a90c2aa1300cc01e8e3aa997287ca5bc555144151fe2908572a88b24142c785930989508e78c8f1d1c4a3bec33493e0a6bf3c6471281fd1de14bf60c48248a57b03a413b52558286013a91dc3190285427e84f8e811a9a4f84831462ba75e3a3431590c699631f343348cb0a3eb07d48135065a1863a341018fde8c57573c30290648c4b18ac26f8624a043043c8104d919b223c728d6c3d5115127560ff8eb285e30bc44ec82f513a922c697e88b0a23716e4a1150dfa0623f8285dcc2d25d53ff6975801b29b13fc68aa94c32c693f2e2a392e285ff26dc51082ff13b5151e8c191550892112c2a394c29d070e6c1c68e829f6f1964a1b4f358a5e07a4a6081eb023a595a788c5b925753ba629e8574916322c472a4ee581da0c9a76dd6b71fce0a4c8094d179a2e3f42767cfd9212e0a7485d4d8581d209d263dd0df141d29f61f38ea0886332740b580e50861156e5a9827709de560202ac2290a9e156c06880548c7f4da453d8a7d0aaa18fa634d35f2aa92de6219846d08692cbead983572a922f8a429cb2f065e2d623afd0cb064518feb198b6f066a2ec2060d56118f60c8203dd621172a0cf45404055845208b42a78233037248ec02a830d061e47d48d682b3039a1bf479a92351252523202ac229008601ec02a923b00fe08b42a78ff329d6526412482510bfa15bc1fe889f05660302114c22906920c1418686410452156e1a4830d01a21c041a5807f0e2a094211fcbdd0ebd08a6068807f074600947f9855b061a0c3c31f86350c92214c1fe8251047e214c2ad830f0c7e0344186864900fe0ff4a87825107e6191c15596b504f20e8c1c5923512523fcc53885af04521ce47ff8ee3084a) (ReplayFast.packedGroup 6 0x1b2c2d485ad00aa08bc7708eef23f6579a777c40b004a57fa770c025107b52cc186447b8b5a015411782330b320d7421a810f020e11ec2a691fb2a1a15e461f883d2bcd2c3e7738fbd07a61ce470f8ee11db22c3c7774fbd8e7240647de8e571fee2c3ea48936c907b10d4154958d04f2009417683f72a8e0c3449182eb17460eac7738a310bb620ec41e87e70f8a56cc507892125ca2c3a23dc22f086a0aa4083835d085a09e402a823308f6102c20483a907ce570639c8ee288f74974ac68279004a0bb412580d3019e007c1868d1f12464e6423d819705ae5b7cae096daadbf3b9cae595b8ab835b74adc95c1265626d2b6ec3d311595b6e2a195b91dcd4e665d182eb29820ea49cc56d9a8364702b6ac48d14192c169958b5724ca2c12b69d42f1dbd3d7645687391eb90d76376835cac630c14b188250a583101c9608402a4eb49d4a24522186fa488255bc5b90b6e2adab67c53111d1583601285ad0b521b447a488d9192e15d45bf853d2c193096041839b07323092b60d045053a53e21f5c8a307d55aae2dc810096bf1c042264195830606544c78b5e9ca30f2c72846c38d863cb293dc7330a3249ea6edcddb07963222b4ac51f1dd159de1a4824305ae58ce0af815d032d456629d8b7e96bb1ce45ae9158ac3f011c18a560d81060e6c1c68c10abff0ea471f95e699a350bc66854b3869216b4a5955ef8742019aaf3c25126061022aefca1314860cec4d4558f83a6060ca578b7f048a094266ac40907df0dd41f783e719a938fe8aa81ed1c7d2b5e56b8eeeaa8b21a491b550994ba5392a5cc09d235152ae01285ad11261b62a2dc197063a3612a25c89105d5508e37b95ee825704ac3bfce1d29f2411423380850a361dfa8ffc51f004a08bc39186d923fe216c9608893061a4dd42b38406a6ff0c8c19086eb02fa13628ffc025045e16b439186d92582224c8ff8250a6eb0fec997d30304a14b1661f8250a5474a8ca178fe896e72dcc5ca4d07890e341a950d00d04a12eae9508b8397560ce41958b82a007400cad951e18dda4782961c9d713d20cbc4ec52a190a62cf2932c5b929c949562aa85daa22b3d341e59114a47f15548e2523392362d62628c2a928b509961328c50a41309448068408a3c31bd437e8dc0a0ef05a491294a282571ceca7c8283053a41dc846812b1cfd392672e82871c91401e04e80c69a5316dc6945003a58a176a7c5cecb07963e2a61cc4ad18713d761e5814f1eb93e8e1e58fa29f3f18c4363854111d12d761e580391f3e400a584c589114523d6012822f04660b0c219843504b629cc078925f11ea12dc4749227030e491a56bc3cb200d26364c6873e83ab2c2456b81d516b9464619e8331140945c633e95d4a02710cc0b588fc9f9b45c480982871f99404e8438283202545c6874906d05163f9a380c6f50dfa1c046e04c718b1231c28b1d20904e5403698191550dbd3b9e39c8ee707a6403288cc093063608aa858ce1f040a3baa84fc3cb07aa4462839c30113514196355944aa02b07fc1029014957f2afc523832d15814116af394b889131a942444fbb895245ea4aaca4b013a25527b9d3a725850e1e1c38019003649526dacdb502cd3a0e741829905023dca741cf9304fe41ca311c6232d923a0a7b8c8930dad022e0278197011600a276dc775064206244784c0981163022741c6232c65398e0728b429c431844b664d4f9aa20f5470e4c3587020e0c27a8c348a07353c1cd83991c6113fe27f85029b875b3c4964db5a28e2e021bfce8306fe3a1a1f5c3eb032d349e8138e8121363f442999199265e52aa675d6ab003246424f5c9fb05ea27aa5ffc31b2d752fc632a96948f4b1c9401287a5168502f608e80bc9747063c95081cb2bfd2d4e1f38f3a86ff0e4485040bd817a0dfa576d5712b1e253a03dc07b26e929fe4aa89490676258a4aed39f1c49255e24c801680c717d403148d3831e4a82046c08d032d219e43383d307aa42fa433cf1b10870f4478b482b850e0a7c7b848238dea152a20fc41f22ad1fa62f785a719d51e665038797941e114c505475d946a28f422a8a428d5b55f46b08ba287af48cc6938322876748cc1918265064e00a40c3818900cd018e3ae80630bf60934a60879907660f5c750947087af0ecc2fd8063049a1e64a608f350eba074c1279471145e35441fc83d70c5726ec22b89c287af5b3c9e996c100de35d4b068797079e5b621d9d1950bf6018c12694c12ace1e6479a875d03a6060c51789b70e5246dc3f485eb07f20ecc35683530c5644341eb91d109d64d4a356cf350cc219748e8800f0036443480793e707ad0ece79a94c12ace28bc4db81d303060ecc1a9862b29ae0f5c9f1847923da128c21643d7a0ca535c78c93e3273e0f5c25188428c57535c9f18479094610ba1d9c279236e5304ab38f350cc2197416f91d10032006ca6b93e309461ab426c817d10460ecca1183d50c55208e80786471322468a3f4ca2f03d207ac00c84f507f20f04a6b47998e4a5acc90a889f25f11d7603185fb07520dee12694c0838718c4321850680c7070c03187250bf65acc90a889f039f2af434741c380c617ec12691952cee17ec1bd81c307fa26da0e1c7250bf61a4432b868f049e328c4da83a907ea18e41b089c5144a1c444ae8ab915e21dbca8d930080c7070c2fd806307fa))) (q (ReplayFast.packedGroup 6 0x61c737812a88fb12dca1e82db85b61e8a23dc38b080651446a5842d086a11ec5388c6b2a763a849408b0f194d11ee1a4838b07e258dc1758d8520ee50f49e28aa327b104461c581110a3e3b42088d4c10186009439d8d4b298238740e9818323a22d2c68d800f00365b043bf8145029e04446c34445888a0654a828445047e065402a822f04660bb46a594510816092c069847b0c820c0c68d83cd14463dccaa395cb171e28945858917172111ee20580cf01a6100c6a58025093a0bb4a4c94eb27de11ec23e9347060a22145a495cb1946381223ecf7300f6572a23dd1f103d64744a609281001e006461683f1291a16248a584b8888b0654119847b04f2111428f898d14e21ce466e83cb1875111611f847b060601541d491550c824fbca4c8279032a08bc119859905da352ca2895e704960fdc06980cf23e20f3447a954701ea0aa419184452aaa29ec23e93510936542223ec98f28ee4ad2222d54707ee0ea48aa836127de572c2a1858919d65b0c1de8689003221b438491b3088a10b4245847d15ba2b540da8a5288fb13444c78ada88f708fc0ca8055004a11f45938d4b28a211ec3438905289a0c1223dc3f7049600941178233075211ec24ecd1f169511ee06780d329324fbc8f8847b268e0c1444282750cb253f223dc2ed0b9e12749e287a3287a12dc551847b131e2b023d1cb330f46297a24ed5cb093a2b04b218ac88b9f4fbc18285cf1b0a50f425b944908f62d76a178ee28b9f3dec2e788fc893b572c9518acd159212745234b3ba29e05ac2174b2788fa08bcaf3447d832a01540e9818308fa092ca60898d075111f611f819500aa08bc1198251048a090c23e4b25a2aa5a9c938447d83a6060c01282ed1a9651444c68409169652d41d49273293247ac1f391e31bda0c8c384847d0c4a10d447e848b0a862eac361c98f13b11896085810511c60fba23ec1ad23e2065c091847101ea11f42a193c515da297c64994b88a871ce47f2447d85b63f948a083cb0d860a2c83543cd821a0f3211fc30d061e11f411f840b019e034c12581951a9648dc201945104f20154012822f04660bb42a1810d02c64fc492580471b9a238c31282ab124628bc7ff850322220f2c1ce8ea88c4b04341a491f1279e399c05e4543880612dca1e936f145e150c75095430a060f9c31f91108a873dcc51090010aaa529223ec195047e102c06780d304960c3c02a822f04660c346a5923728a2009423e82ab2cfa248c5178f3888fb0d24ac68279086a10b48f882a9124628bc211943d1dce3a84aa194c1287e4da223dc5432b9611f423d46178642061c76d4613948612744d4447da78a50f455142dba322297a11fc47d032a0b6c3fb80cf01a60fdc125838b00aa08bc11983a9061e0c3413c94c1091638343fb94511a960094176823f285210ac212967d05561e248c18fff2b7228c4ae58f5d17a6058c3098a0f164e2c94197855516fa175c5ba4613931e2cea11fc34928a21cac8f8823f021a4c84790423f869209e43fb8d4b0e5612dc232943d26de0e2411f80192b920aa4b618fff16ba56e223ec19505b61fdca28824b00aa08bc119847d27065a2c155958d0f120e2c17683a929820c343098f7b2b725b742a1447d85b6065412583f71c1a1fdc395805508f9184e3099369254648bc8dc46138a8631a4ae5447d819e034c125838b045e08cc1d4842d086a530418782792b1a0aa468f830d1ef6064cb6f96db287a555424d8bd288f7150cae58c8f11590b6e0ca87f705b5110e5d182ea879b06bc92f42db80aa0ea40ca822f04661cac128834b05b6579c93981ed22aa478c1218d492c520d4c18782c32cee4df46ef42db84a20d2c0ca872b05b614941e686f52c510f36128834b00aa0ea4012822f2bce49cc71f8d49172d0b6e1288055075208bc216843501ce0b6c37b83cd187e043c18743cd8c2e039c128834b004a08bc2a48243296a10241b8842308fa0fbc0cb810b03590b6e128834b032a1cac02a83a9045e0f3437e86130886583c6d382d505b20b6c98f43cd80aa0ea4128834b032a1cac1a983ed0811065601285ad0b5211ec31c871f032a12bcac484350d461a747a48eef294647fa0cac3cd0816100c06980cf0c4a0652587c0252d26042c4714625804a16a42d6847b0e3e18e433386b100aa08cc7a4960d26ae5a544058435294e0fc437d86a11b9a00440488167097209e464c8781104218946d283d322460e34881419588f60f34201840b0496034c0678cc70b5216b402a823307b6009438f86391e924d5cb4a81c7032a1bec36586a123e210b42119281060a09e458741958e3e0bb440584c9113e122c0ca4cc7804a16a42d688d92c22074c0c193570a7e4b622e7d10d07110f3623d80250e3e18e440b83cd109e202c2d485ad11b208bc2e78cc71bb7563caf34cc7804a579c46c8c41296a3b8468182d12c61173e012847b0e3e18e440b88e90bfe213c40584a9079a0e2c33385a90d62015412583f72892173c2648cc724f6376a770cc410fba09146814a77865629da53ec26b24b911ee23d8647061d11ee23d830e89031bbc240447b80aa00941178eef08f60e2c20584030496033c00f8ee10af20d7421a82a9061a248c9cc8a2f14f93bbe257872313ee538c2169589295605fc08386a10d3a108c923965706fa4b0223dc47b0da2) (q (ReplayFast.packedGroup 6 0x25c412f8a571252010492b88d50dfa30fa52bc7f70716264474d8d4d14ae5b4a4b8c22f086251441198005165250f42a18bfd1b9a216e43183de8a8710c43fb800528a2352c1c5854322de443421384a310b6460c94d896187520fcc1c4485b8a4e527442d91391b9a279ca678ffe8a8700141c5802504f2150c49492350082495c2518dcd005208bc1198251187e015c37e82e910c6254639c8fd48a87122c21887f701ea00142cc83f304660af4129854304be264474d8d4d12a225c458096f512c1150e3fb83a90716218c8aa85431a9a349a5fed13f287a13640c083f3289255725c8c8d305c52d3e85690a89537430485a8669217929966cd8d9090b744e43ba885a92e70b6c6a64969a272216e16d8d4d13cd02ee05d8250886310c400285ad0e4600941178233058a0af40728251153651ecac4810f169e49ba218c0050b5a1c8c012822f046645bc128834b10b644e44fb8a9b095e06042e5824903c610c242dc723004a279c4fb8a9b2b1206041f985cb0d46092442d8d4d1b222e4404e8a4714c229b4b0d8a6492a7127c4b4437786ee11224a6d595129a25cc196895297bf29044d3833b14212f4e0cd809d24512956b298a54939716dc2dc89ca970b04cc04a4b77909e53825a7c1e3187d2d06246849b14d129565ad8b412c3a2d3a095c12b133d293e9b4895914aa292c2d88a4e83cf247406081e70a0d2dbe89f80289553589c2d74a9b8e46224cac4497196ee2dbc5c285b112e125464a88a8b155216c454d4ba3959a291c560930d15952e4649a8937065a24aa2bfcd550afd2e3e0098b7d9bce13dc7034b75962a4ce45cf4b738dd20fc25b4c34704dd2d2e3668f9e966b39e44e8c39120e925b67bd92e692d710b44b1842292d312545ef4455939e11544e8494992922954a348a4e92cf1b1c3668b3892c755bc21a495f801e498a4adc109111e58ca46bc8d7032925664ac89489297252c4b6896b12d2259a4acc95912c6257c96e895a96671b8c95a4b27964e43a47d48285210d2cb639c8e56964f2c9c14f828d20d92c9e7ba82871f19273600881d088ab11544e64a5794ae02744b04b23886a2b8621680e7242d2b6e39c8fe695af13545cb85ae836b1c440da42118626084252fc4f728a6305252ec025131a3bba524c033007a38da502d4af0da21c024d1cf11167d266ea288d4b0a4a59f4ac083f0931b1b1c36686332d9d21b65968b35065a298a3d1c32b149118963ba944a8b9f12d40b444b986ea18920cac18903020582088d59902d610ca078d1c11c265494a4d4087aad60baa02fc34907024b9c4ef90d7070613dc02f945a800b044400284b11a7605a2002c4b9045e01540ca81110b9e0014aa1823328a2021c393864106065914a4c80f0810f065425c822f00aa04442e780052a86021c155886c810f12e4043830c88cf115c4d14087846601540ca8111045e173c00285032a861e8c251827907160094163899106224194ab0825f29d216bc6e68323084e14245d186f52306476c971846729f23a84822803f03921dec8b5879b010e09641cc907a897308bc02a81950222173c0029543184a009416d84b909aa352c1878b4b1b9e53cca75865924fd23d616982d5110b516c3bc8196897301540ca81110b9e001461280251a96514425c8b4b270512e6117819500aa04442e780052a860b6c9bf842d02d60b54a79830e893b127425c45cfaa0a26341ff8ce088fb266c5b985cf290500160028111032a11f439393c3110a19048b8834705b52216088847d27861c9c0028195045e08cc34496452932194c32c888501e303c415483231321221639386890cb253aca4c93ef278649fc16d447d88fa08bc0ca8111000a55ec155950f10db5a2c3c48990906b13945fe45cf86220cd44cd447d822208bc02a8195000a11f4a8787a3094609e41198543274e20d49ba88ad2892173a41ac195000a044423e950f05da08cc11780550b321e8c2a1886d274e09e40e98a210aaa176c41a878b0e72081a436cb9117960cec54945438946543c13c83f3075251244368543110a2b84580833b14ad221645685cf8e7239422a1c5430e72173a2a1c7390a863ffa436d1550c12109c73347a3886a0aa49bf89908eff16dc2dc8b6914ba0cec591473d86762b022e7cdbb1dd5150e3348ad689730a7475f81f52099127614e820303ee39aa002c23300aa12740ca898d000912769838cd0800b044400280550466127433e872709723344aea44b98cfa1c9c98395d4893b044400287270cce01541178233293253ac3449645113e194c23e827901e20aa439c8e4d1fde4f847e4447da9f60442002c1950fee065401282331a96514400293832cfa09e42a1400584660c3c02a8279093a001423e82c7061911f6ae596d3285e11f2002c30d04f2127416382d10e723fbc25c8fc9095a001225ccfe70cd23fba24ec7391fd511f67da8e4d03be1cf461c447b87e6522a222d6af06560ce450243cd86660cac50a423f83ee38e2095c9a508a6268a088c44507160654a828233045e01540ca823f088a0e2c20580d328a204443208303079a550c3209499132250f419184b7290904461828445071606546a58233045e015411f840b0496044406780d3004a0bb41a48b4b2a8619641a494511a96030c1c58667293253ac23d847d028a4d1c6c2888505d6) (ReplayFast.packedGroup 6 0x15b44828c6f1362138ca1e8b310f1212dcb798a6489c729f4347854d12961a3c81c8659278e555c271831693631a3c637802528a224142b696172072352c128834b136250f459883270f1212dc886818714ca1c9c6f6843a93631a3c2a694a3227233cc4a5c2ef25424824a4a84a305b626c4786809d129533ce81c868f0cb20c5c9e384e3831e138a5b7ca87091a2a12134c26916dd33ae85a83d31e2925ce1d48d0924e6352c292842b12e60aec16f962899cf234c21d4ce187162d721e6c3cd131e27ea66ec4451fca0a547c54cd58c621b1c36696ce99a30a3c7714cc78b521b4468c4cc1a72229f246bc02511ad254e24d8952931b06ec4c64c03811e300a653c137219d324e38c92ac86ef197c1bb45c98b924882647c5952231107e255841e98d31c9c4844c2d89163cea5f1c1bf19cd2f86a9f9238975b1844660442189de1082425c84b27d52eaea038cf88d4f1a9c96948fb837e350a360c3390d81222644488fa91cb14944724177804a05da5d1c71f240d2e061768d9695e719ac5794b418832484259eca7d293a44e259bc8d32b7d2cc66e49346914f098c24382e9114a229a133c96502aa054c764426584ce0992596c011297d2c4e0858105005129961398ee504e125967be909902a23c3248cc2452c41225e46982e68de31c8cac444a58e46129444b4547a8723b72046cc71011a3732088c005022110c68a3914d1702059a0afc4f70cba5462088c15f01e20434088415fac0203c6002823322de044458980f112ca1fdc1a5822f0862279c8b7854728a2352c088838b135e1bc4a51891914ca04dc0af8b2d2bcd057e0af964b1c8e30b40f74a659a9629941ef95e71b9a00640f74a65a99e2cc248cc9af13ce463c48c8a6509564534171925713a92996598914d05c6495c9268e9b14ca2eaa598d64b13a91bc64d787f7045e279ca288d4b004a4edc09a9347293a2cdc37b86f1228e0924596d257083925968b7811112ca2c4e9b181a90962059c63883de934706a49b24965886245bc2a380f10222166401289a313c62594530c49913d125964c78b31160629844b249a3845e279ca288d4b071616649db8135293a2cdc28f86f102ce0664a6789a28de3109c8c18919038910c608880f128a2151c89c94a3026a5274117934726521bd437b873f04a210c40d486f1031e4d6a218c22f022244e407295e724ae042c2184b0597c64cac5d649699fd20a5c8774547822205a425880f10fee45bc0888169091608bc53e89e70b3226bc6a684092bce151c5d5898f166225a44b24547a68e4edc2a3956b17b9268e5828b0313462cf253eca7d12e325c45898cf31eb52c4e14982911ec929f668b941d1fc20a7c7ac4a618b725b9a078c005046604449ac8a6122de16b41c5822f01e226bcaf389e724ae4964a6789d481e309445308111271244e408580f094cb4cacb6a47018dda1c02530c5cf022125a62aa92b292c74cc41d4491d965a405492644e388120a961d083f0822308cc08841e5a7ba2c4a088c111000a0794271840922720a943958d4b058a08bc12893030696173448e9283193924761a591390e560b7c1a9843526e612da271c2a5022200140f282c513ce1fdc0028d4d045e0b6c57693c5287a2e8c25b8b4114ca02749fa8a60854b094408881e50b5a16a41a5822f054a10242e6930309c62dfc21a42a58b5a08bc1a58111000a079416281ad004a247489c8409017e03a4023901304b60a922a3d51f02d6151a48ec2c5135e24744ea92592b85247616289e722de0e2ca6792592bcd221624d915e883b49341e98f1883cb09445f081e50222001420e94510e561fdc48e919f096e10b44b19575084606b41d4918f110a534248ed4a312d110761178c6917c207940888005004a16a42d68487221a4a6c20e88e903c6579a20ec34907162fd453e841d29ea48745bf891d085a514c89c4c6983ca45ba5f0c1e5022208bc886929b235e579a530c98f14c124764f384f717ea533c6a6924f2b5a1554a9841e584a20e2c0f2891d000a0af412f827917c230e64c88c258e723f425f0c1e5000a0af413180e5004a043c152491d84a2370c088902d0f66551c00282bd03ca097c13180e50b32009408782a50fee4e6cb7392b30dc618fc9768d4d252e2ec2152c5ad11d222940f1822f187d079612888630222001413c838b03ca51443fb8b29045e467c25b886f038a533c5f082a490df29c490441e5821e001415e80e5004a49bc1178c25123a21bc1eb88e903ca30fa612c2bd165229cc30a8ddb08593056a178fd097fb451484c4b37a8a21cacac0862329452c066e4832692e30a5414782971f25150e0558b368277352c538813a8863009466a83a8822308cc0888bfd0862150c0028971246a0944580918f21a12c06a288275233e32f41d1928092e32ff48b784310fee150c002838b045e2c04218854317fa044400282510fee51441d4843509aa135c44294d112e122161a481ed05ba0b7c1218884822308cc5fe916f08621fdc2a18005071608bc0888b0191fa2c044f385af299e07125fec543000a5802580c78905b635344f38a579d0654d24b9c34912c2198c56b4971894632f22a1c00508621fdc2a1897122de149c4b980e529363c8c00883a92d860f7a4b9c005227208bc4f3937f12e525c60028431045e08cc12882bd01ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13eea33895112e513ce27d84f30ae92e9e0dd806500512e460598b56960300945804b6faa66544a1e6c3cd249911fe23f83c296d3009444994e096bb09146f24b59851a43ca5abd51d24f92d56760829f1c852c16ab18a8095473924141829d1cfd151e2a38aa289d3554401984e894a739e4a538a5305160e348804adf87a2413a4a9c9532622292c559911b15bd29465748a51178d11d623a933c95fb213c6984afb803247a2575cadd06b60a747764ae7a5c60924981953c95bb46ec86d47358a321cd2556d05f1ea23eb4898908b006a50d2554caa91ea20f447a64aa987aa0f4c89548c38c8e0b0c4618434954f1a14a434aa58ce2548a551ca6f09362d62529ca531c9d2a8659f898f16ad29fe578961d15f529ae047923a94cb13242bc4a539cee0a2c753495394a62ae456e895315f525464a8932b14a929762a9963c94ab519c9d4495194a225445824a518ab215545e24a4fa0b6449c42090829363439474b81fd206d25ee012918d244e4dac6a5850692e74cac57e496995d6168457749599fea0e7c1c98e4e92ab2b945758ae71499254e2dc92c892a3155c5e349198996126c5b745d38ba653520f3c2a31231019e1908189030e1e240e680c103ce019a4a5cafb0b422bfa4a4cac126222b22492d64b25352396ae483888adf46d416a9688810f021c2b7830e8bf317e46bf482385462464507481792f225ec24789808e2b3d1c9d244438dae208c7b8408b81160f548d2408b91ca3ca2043c0f1010e0aa4221824d046a524c13c8d20810f03c422185fb0a5617ac2fe824d0866021ca12813b058608d4a298715248e2492043c44300aa011c2fd83a906f617f42f58d1f01e214ac1fe8433086a00940d68235058655ac38a82d505a60d4c043808b28464df238ac30d102e505a221c5fb01e200941fa85fd0bd60acc2198d1f00aa41541d4837b08862de4b5f8c95077d110e02a822d054e0734221830d17e21c52221d6070885246e7d683d51da5106e010841b21f504669408118810f0d241a98bdd022e021a3f4c4990fd124660d1893692132da464e48e59c4e07f477948c3886612a4b1d956b084522e662b899c8d5b1ab4919486f897612fc2608bd08e171c2c35f47e9891a2e9a356c91b091a2d5231ac6992a4117ce4a98aa3154e124c55045e5934a4e844d445d9865e28022c8caa5155a126c5f245478932127c53540f181e206662fa8004827712acac640f18bea03c409d950f045e08cc2a381110a4a191c2d785870fee352c128838b0b2241fc43188810332062419389908b230fcca8786470fee14942d78a7104a209e42cc838b004a41942c882bb2b82128c26a89190bb2264481d45d9a6d2293cb69809d12b11646012810f05622e448c7925708f504ee117823301e2151c08885250c8e00941288635114a1fdc1a58aa90b2216bc538838b2bce04ec904906512e62d744c88e9a8b2309440868195057621bc16f82488ab716a4681454781e208cc32082c5045e043c81c8107104e17bc1288c3f004a15b42b38591021a326cb0b854d057a09e42cc838b0742252c36f872714ba227c2ad943d0a8e2544a6e87390bb23f9419d8a09141a175c5ef45d9a4d22a2454285d71505151e2ec8c150a8e29fc4aa809d12911766a6e89c1137224b438685d7015216dc5e98a508b2316249de8a708973580c50743cda02a3ae41008e5684d3236434885671955066681d8c1481e709240798c3e82770e8c46140f181e204ec0cc82330be616ac2f285ef27063b342ec963901060ff4adc4199827603c41178025229255ec12886cd033213640c08cd5117209220ccc13b01e255ec117802519aa579a09dc0250fd203c431c8251069603c42928233045e5a2ca28958114e2161c2628199097204ec484944d05de49fc35692a105b6596c9e188c2827712e4078872702761c9c37684b9033203c4292958104a20d2cb458587098a29c4a288233045e0e2c012848b2bce230c90492730746011c44b826919ba164474d83cd170516462c88c14897303c4292958104a20d2cb458587098a29c4117842b09722424a2692a12412596c9e0929b075112e607885252b0209441a5968b0b0e1314215819914e25144119872711860e8c670841d19a23a6a0ccc0f10a4a5604128834b2d16161c26294511a9608bc2cc8025097206640b4813b0e4e56441f984d905de49fc0be82db11ca295484c413b82d206b4a288d4b04a20d2c2928233045e009446184092bce0e8c032837123ca011c09d9376833303c4292958104a20d2cb45858714e208cc117838b03325134177927f25421ce4a4a82db1fa1066612880f12d161494ac0834b0b0e131425c87270dda03c4245852514e25144128834b0c3e08cc1178599004a579c4619209048649cc1d18047112e09a46c289e30332279495a86e3002e27a225cc0f10a4a5a2c538842b0972513448ec2ef07bd12e6078842b2d1610a4b3f85252b0209441a58587098a29c4a288233045e0e2c0128727118610241d18ce109721074a028aa3123903c62fa80f089c72ff44b48293051e4062078c0f1004a138c2d485ad0e3e0612271c4e3086a03c401294510d1e241481c84e31a96094411789b10e4e4f0426c944d221a06048ad49b181e21a3c2b68a7104a2252e1d0947c89c751446a580f1046608bc012868f2c2e) (ReplayFast.packedGroup 6 0x9464d887f22de12d4068824f018610cc0ee8347030635e46028d6116e207f42e78abe83bb16b42d48433004a1b4436584af0a8223a4a8190552d8e20acaf08883046e3a1c85b81dd2051326e127851f0a7a2d5c91b8c9b0ab523d638388f49c0f5acc9a24cdf94fa279a074c1bb01d20b7466f80289c0b280c18089fa9bdf098c0af4215800e012410a823723a10b6637a86ed0a620b62484c6ed05aa24221d6c3ad259a475495b44f181e213c26f6c24b01e113c631d86e909e1379e10682349bcb47842244ddf91a6581c1744ddb84f247026e7c24f0009369e2c384c49b37054c07d4d9780c615e21cbc5ef2d2907de1cb90251b2e3f3c6cd81f503ee39fc7f9908c9b373c2c6d38d9a9b6b0f6c2034da78bea369c1cb90251b2e3f3c6e7908d1fe639fc01f8db50f061d248438dd5873637ca6e7cdb50efa1cc41cb90250332419c99d90869b6b365c2808fce96ef01341c88074872f0e5c846853f1b6a09341258b771b9b03c4ae24dc98d1e2d1a6dacdb5211a0e5e7858d9b1b2e3f3c0cc9067057a44e410089ae86db14441019199072e0db26ddc6592b3936d678592eb00c214fc0f583d5211e17bc7168005062d369e002906692bf257c9754da58a7a45926cdc3d5211d365e1198b76995b0e6c6de4b77a11e0f547854b69961e3afc1cc8eb6961f0e6c1ce91268e7b2c3c19e873c961f291c19c8a4a923b32b443848f18aca01e425a886691bb01e42b5482b94ae173e41595391f0d16ae1f383a88acb042403c856b0c7245ba0c5d10f2241042625a961300f34d642d580790816173c08685ab0aca00142d485ad004a12d4b49914b11ba236455540798b9e03c40d3810900f212d4955410981e2069c2d580050b5216b4012824b11e21b4c36686c7229a5a4c91283f70316452c709957f21ba23a497c85411b6a042448e48f181e216ac00285a9004a12d4ac6969322962ddc46ed16f07bd106e493841b23a50a8e151835691b71bb4b7646e9804a23722b2c5650a3e14842b545658aca12d42e79147229a042c08286e901a22c3c00c88f10ae647345b446e9896a236c31c856b06ba1ba49e448db8b9e12d4ac6926b020a042c8a691470aca15e42b980f1046a094410e939511e11c8611692c48db71b3c36489ff2ca119d638b86748acb12d42d58721004a1b6c46d85651a6904c60c4813111e1364603f80629b172b9c36f416782ce04cc68f4431804a10c22b1c5632931361e81f8fb50516408a590c5b70b722c826aad4ed0ce219b480e4d43861e42ac1824cfd8212011a47ac8f522c5178e27784eb28a9169639085210d8e16942f18cfd2ca1021e1278086993b1be464e4121913e048269dc39b1c55297652e88709a331c342d093b099f70e6c7194cdd87425022663c81f05ca18442834c659afe5a125f0c34910c5237646e8d3097235b448b74b57a072543255cc641193502ae0558a8294d700fc7614a01934a28f45008a4fa71e4ba24f0d5a5080110566ea841518c92566323857a92ab1bbc99348ed8a7a0e8467d45f78d0e17dc2bc48e5894e4ae2461c4a3082e23b426c86f529cd00c6018918a911f0a349eb46e98b56001203ec05b00f917261be844e88070e6c20144519a362a520f8c6df07e206240c0818f08a207c223ec5c90d49100e1c68ea285b30b640f54157833602740ab439393c20e4c1cf8ea6811f256466e8e5880cf019c0d3824f049605a470a93f1284a0c3404782a705aa08d4374831f09aa12d4395408f80ce05a425a8067034e0b0c0e58315045a073418693f124965094012824b049e543c395808f1a3253041d48be0811f04dc6ad959f05b254ea033c24f004a019c1ff830d0496033c0698403054e097c16882d305aa08d402381970dd2023c18f8b570e56223c461440381a6092c033830d07ee0b0c11684030dba49b41d494c1124610cc2548a5f11c9110e56a8af1157253c457b4403858608b40e580d3019e019c1ff8025086a100cb548bd50129100e21a8bd5198d019e12582ed061a100c153822d00ce248c1278a2f09f6293c87240678496100c15380d3019e08b40e681cb061a00941fd896d00ce0c341fd896d0886065ca718d3b08fa2b7423a843488870c341fd896d004a0b5c4698955003e1c8c2214955849e34ec23e808b16f22552201c30d0496009412782c31cce53a411a804704c20b4c16a80cf01a61ba40cb831f011e4dec5358b9124fa13d46a184030e5602f44614d4387f64dbc1c04a4f949e449269dc9910e75349e71582031dd9278688383951d7d25b6a60896c8d871b0c4f1848d13c13486376953699e733cc4f14d1f804a2c4a68dc49f09262a3a081c1a702ce040c08489509a33581c1754d17933e0cec5034d0987363a7267ccf430796442a447c379111d33ce0d289d88d871b0c4f14ce187fe37ba66ec3951ff133462d089e4911f223c0594cc788661bfc1d44cab849e284264ecd8505d52ffe3838bff06a532561ea8e9c98af388c1ea8e7c96ff15e4a5484f30a3e571ca8288d916fd25469d5963289f7254427d91c897fb1bbc37b86d697e30d6c56e829f1b152c161cd83991cb129de1c0953d0a8a0c7a436c86d160a0cdc53b4a538736294a5f2c04b09d12f4e92d86788ef3559488a447f85922b3a048c09108fe1de25e8c6d3198d25ce3518d30863f023c3bc8593063d)) (q (ReplayFast.packedGroup 6 0x9e4176835f0f9a1fe41b588f309ca14f483684610cce3ae2272cd451a8e00bc289835f0f9a1fe43e4872f0a9a41a40268369281a16ec272853507a2568439a86b50d66206c40e8cad08ba2054274819b09a123ce0db82a7056a07dc01785d30a260d7c3e4836b0e5e09e435c873509ca23cca0683d51dfd23ce13c81b7054e0ad40fb85d30d7243f4333850d1043148c29e83a10aed0dae286836b0a7a0e84300c5fb2bed0dae15382b503ee06dc01785d30a260d7c3e8876904f21804656918509d24a3c47980d51042030c21b82a7056a07dc0db85d30a260d7c3e4872f04f21ae40a9814f0e6a13942ff8f011e0a3bfc211836b09460f6c20280870811180615381b70c023b840a78f029dc30a9c8364d0188da45ea300c1b70ba60a9c15a81f704f21802410cee30ba518062898dbc8ba708cc1539085054e0ad40fb8519036e015411982a71cfa09e4300450d854e0ad40fb8055046606dc13c85d3211639f428690850c033b1c65645d3854e174c1ea8f068ba70a9c02a823318ae0e7415382b503ee06dc13c85d30d7243f43348ee08ba70a9c15a81f700aa08cc0db827920e2351c8378e751a8a3b94836839d005e144c1af87cd0ff2208435a8669195a340423184e50c024e046ec85d310193b960db8055054e39d415a81f720de09e41ce90fd0cd241b2771c3d51df93b861ea8f029db7054c6564e73845a39ca76bced702a6053c7a74ed79e5605448764ecd81b2507a763d071029e3c2275bc5230a7a45a275ace971d6e1ae475a4dfd9bfa0942762c17300920344b324035829e00d406c8605062647dc07f484181b200d40a7941326e203fa3bbc04300b6517a30bc1390c2d1cd639a87328c5308b47b741b7836e210415a82b30f960a9c13c82331f4e3de47d686050cd20e6490080391da906de11981b6875f0e34afd41b790820ad415987cb054e09e47d38f790c0a06dc3148667075e4abc7214629836e34d22b9c5231b490ebe1cd95ce836f0ad4043838b056a0acc3e58841054e3de43028279036e199c02a95cf1c8506de1598841036e3fcc72141b790820acc29192591ed615cc29e852d0f5a0ad41538f7904f23e641c58f9100a21f2c30281b71f4e14649b691370f921f347d2872f0eee20841b583af0c520f6c7d086bb077a11b47d5484187aa0acc15a87cb1d9a0a9c7638841045a3b12769c52311413b361598ec387aa3b2a75cc577010e15ca736c2d71cd92bf631c8afc9d53349c6b2484f804a12dc4278639032234c2753cab7257508ee2dc823a9d470c0c21d4e79809a0e541b54dd581b21814a3c4d6587923cf42cc909e900f0e6c403442189fa1082166c2cd1ac9149e2c7852683231b4c0c84d8b8066375266ac0bf1b1524260dd8cd48cbf1bec73c44478dfa242202ec05d088d0ee632f85c8817302e41dc413982724e4a0f3c4cb03cd300e0768c02876700941d94bc986922f22453c1bf114d2cbe8de8b2e9d073ff43ee4bad8a422eb2132c1bf04c9225e40f8896964b06ec5924625804a18924cdc7a71335188e012862287af00941eb4e7f868e49fa2f0d0330bc1108628284209097013c4254e798c32516a73bd4ab0db939460128f708ebf00943af4e4f8a4a58b2274c5152b9a13a2724c3ff01e13916181852e9c7f06ac71cc4a32c5515862b08eec9c5b05d488b4bcd8e261c345e64a598336067449b49659cc256aa39ec73d15c62b3419b8a5884cf099c4b28f17029e3e02711d5771ee538762b492809b934854b5985968f971f2c70e49718a463b423e5c2331c463d943e580d11c8a00147c38971058a07fc4d747cb9dae37247228f651c7207fc28e803f0f96147c89e877b0e5e03c471184071da20f6c7168f6d1f360e44a4b47cb9b9239147b28e3903fe1f2c7d74e399c4600147c34dc99c4600140788a7d058a3722716c3e71f4537267f98faf1b92388e2fa8e1d9c3a3ec22fcc5f90b1900c60ff80309c3b0f5476b4dcf83fa1f2a23ec47d1b8115c628f950b0ae245646a54d61888a4b0a47dd18f11f65342573d2e3260658945734d43a4e20b9264dc11b05c5301692c87ad2bb92dc6392868c95ff425c8318e81204e425489b909087e303441f891ed00fe29fe078823487e308bc21580d100fe24a453f83f104a20fd457f43f1845e10ac53f821b01a224a411582410856453492b8e1305c601fc1d191471fe62dc41f8917b0852455c90a886310cd2dc621580d112522bfe1e08f3a94ff08bc2ca8f3a92cf03440784787845a3bda0efc1fd0f0e077a43fc5250b4a259a31ad27727fd0d4631a8350907b12342498afe8d872b645618aef06722b72293c2412b7509a6a178e4b1fba575c7d941dd849e26d48df902d14fd06466e786d103ba147c0c88025049e16a4134925883bb009436586d1032214c447485ad0b52149c12783f7049614c497c88012395064636885ad004a16a46e7826903ba12a436584af01a2093c119822f0d860b14083810f29660af41d9819117ea09da361c24f22de52c4aa28bf506922cf436145278b5a16a401286d11a863d2441e41dd9b9e00940688c9b10fe0774b008191803e1b4401286cb095e030c21385a90b5a52cc43181912bd656e474390b72bae40a20c8cb5f032237020eecdcf004a326c43f84b501a20e2c8b781dd0a4e391c60a89af13260cdc4da41dd9b9e) (q (ReplayFast.packedGroup 6 0x30ec62c8847189a04540a3c0fd060904561168c470626060c1a3834918a60b2456781f927ee2fb207fc11503064fdc07f8bec822b0d240a38d05028e04549fb806307aa0f2c1e98c29182e308c0a4c5892851051e08a93f70106302c617829d10921e0c39c87cf07160e341ea8c11072e386208ac18301ff07d4337808281f3310485d40f78a7e576a06fc8690d21025e38d933480eb0464b6c403580960e7c3348075105216ea003c0df012e03f493180130022380c29192bf000e30a4719822d1ce23a741e98ebb01ee3b045aa8519006a39f475684471bc217e43a0930b09b64a4c75740f7800e03f495f8e3307a63aec61480f6800f03f48a880071c06143407e822d000e037c04b92630056148c07c8519022a0a7c29d867f1a2636f207cc1f720c244a41cd80f8800f052407f80fd1c06037c04b92630056052c116814721ea44a400380c30bf605345fe8dfd0312489caab414d8bf603f411692630026003c70182512606337408c814d05b650f4219825b0845053607e8e030a4606e40ca8249114a1a9c6b0414b81fa498c0098447022b08b406f814901fe03f470193f3012e498c0158011022a411c82e90e70366012c042829f1b0244d491c80db0bf24c2c88e41158a32187c6568807053e43845f881152285052606f80971e96459c0a38f530a320a7c656414781fa454207cc0d9050a03e4402876109ba137c48f40ff81be025c07e9263001e148c95f942d01fe3d2c67d8f09181e3d4c3428cc481ff03f4931800f25d64fcc06f80970056004429180ff000e44d491c8de10c4e132466240078736051c039800700121d4c04f41478e8e1d143b287512cf203e207fc0fd257e148c931800f0056025c06f83d307963524a16853f27e6004404c80ff028e201407c84dd09c214643b0872d22d6085407e9263001e148c1168cc50d0a41820a3c0d901b6422483e9081022b17e498540ffa98e0dec26d40df845a03f4931800f1c06037c7b592bf1c86148c76a8f6f010a4bac11b942d1ef23e441088cc50f221a143e78fa726da1f2a07bc5fb028d037e07e92bf1c06498c0098011001e148c3148ed5041a17ec26d8d8f07a623b47d580ff1f31025e07e92630056004c7018523257e153404b8cb91c863b547c8814902aa05347d580f7018a08b42fd8f6f09b63e9c0a387cb0e661f2439781151ed6012c0b980df1d6e3e6208ace0301fa025c95f85231daa17ec26d9263005632e47c881551f56051c3e587330f921e6c1168f6f001e5934a1682c704b23de206fcf6f1f2232ec65b91ab1a5e10dc08a8fa510f605ec3b9883b01be176c1298313050e55e20a3c52301fa06e4342814a81ef380c04b86291c06025c07e8ed51f2205547d592bf1c8632e40a292630026004400780f71ed6051c7cc88ed1b1d051e106839101ff32e46c78de10bf616347d388a307824c2c19383e91f4a13247ce8bf504ea3de207bc0fd24c6003c29181b90a7e35249758cc5049609142638aec812f03f4931802b1c064afc07f809704a6051c30f81b709d203da0dbc28d029e33ec2894147828e03f476b93f30a4606e434285fb02974a3430787ad0db503de9428e9c812f025c76380fd27e6498c00985231dae03dc0a3d0f5029e3d4a07bc4470c2203341ee94890d9e1b241a988bf203d025e07f80fd24c6004c0078523257e025c0a7829f1d8e38cc67d936d0a322df43e49251251e45ac0058f4302d6470430d82d3062208b477c943d042e108c2be90352a4d025e07f80fd24c600ac009800f257e15347638e9d1b46367c7958d090a322df49b6814b028e40f43e481b300962f9404b80c50e5a17ec06b80f702f620ec2ed89e481ff3d2c0a790e681fb03f40db8461005e0dac13c85191baa09e40db836b08c200bc06c940b08ca03f4119805504ba148c1538279036e0dac230802f0a260e2c28c80d9111e0cd407f8767108a4ffc33382b50aed144e28c8d5c89b70e2c2ba82b58a7a531a153c279036e0dac15380fc8567093c4e0425d84f206dc1b580fd04ba0a9e2898461005e119435c8dd484bb03f423281b708c20dac119827904ba3b347a580352bb109762328233054e0ad4159822d155903f623281b708c200bc1b580d904660ad413c853522520e6c92880fd09be136c3b0872f0f360974189906106b645b469183db1cf2442229ac46100aa0ad429a838b07362c3c2b991008a6b06dc1b582790a2a49e2232c233056a119487a83d51e59119623283d50a6916ee0fe8c188a6b118411982a7056a0acc286d0e709d30e6c519446584663cac232851306d606dc230802f04f2143441084e88a1b0364333863501f913a667f8f1e88cb06dc230836b04f23c947668f2888c31194230805509cb0f54713446188ca06dc1b58055056a118413c85130d7200f46ea446586d6015411981b7056a3b0474e84e51ce24a1467788390d761d8475d87eb1c5645ec680846523023aba272c2b50466015476081b706d63a7413c80351c65019e127857900cd11860db836b04f238d44208e7286d70154153836b0466315a1b5c2a7056a07dc2e9836b04661434291838b07363b8435c85f708c2274429e85751ca2093c4a3446186d601bc286838b054e0ad411985230ba60e6c2fb81f70d72118429e89d088c339444e2436b836e00bc15382b503ee174c289850d0a46) (ReplayFast.packedGroup 6 0x1d14a8c8187026a536420a86a728a208d240dc0930aca092c06781a7049e13d46a582352942065c08d82dd29250b3e17d82ce85931594049824f05da0b240ea810d2a1e0b1415d872b2d160b7c2b742c9834e0bb41258093049e08d416480f9026a4dec0ea87ac859308d4176802511c2024c40d88792d8a0b2243cc1a7272d0b260d3824b2982061c09a9541063e0b241738e1302d213544b1840490370434733411b9c56081442b409385da00940d3824f0aca21e443f88ab08765b340c7811b012613bc28f881b0d4e385411a810b118d206e176824f034e009443c887f0aca0754455409385da159443c824f034e009443f88ab0876046c0c781872d9a024c1178d4b28a229c4580809510361a9a049c2ed049e069c012887910fe57c42b288ab0876046ca1282351172024c58948b9a82a07fc71548ab849e0bb43fb888f2be121fe176852310fe45bc3d68c0503960ab4925945690f315941768e47046639a4447843b10fe063c43c488f849e1ecc2d096cb148521fe21d96cd284a0ab49a94879845a069c17684ef039a14a45c8920b1a5a4d1c35348778df21a9a434c24f1422093c17a89f490af3594a66484b87aa3f7a2c2d0390b0a0034ac045718bde15c2423c8712a360f92422c03b22f901de821807690833a84201c39908050e0e02783829073187cb3a4829838e194c5b84821809e502240dd31327e1181e1a986a10c0d08ee38692f4812f08ec8ef80968f4b00943d2446788ce267a145ce2919ae0a2c4894807871615e2402c5f5080e08bc99747958f2a201c0f982011de920064028801100e0f5480d81fb1f81201e77581fb1db1201643c83d50f2920060f982011dea0f548254083810639b2033c08300cd037e04180de8fc7020c95e447d810611f2074c08301d117e604185f88f5f020c70347a5810621fa2b8c0830ae11b6e04186da8f43020c64e45a5810616923c9c0831bc91e460418c648207020c0814773810623d20f8c08303e11d9e04189508ec3020c5bf475381062ffa3a8c08316b91d2604189248e8b020c99b474181062a9a39ac08314c9156e041855a811b020c046472d81065512383c08312b51bfe0418b4a8df7020c56b46f38106281235ac0832c650fae04183ea870f020c1c346b381065afa353c0831b091a46041968c8d17020cacf466f810655a231ac083276918a60418cda8c1f020c6bf460781065742302c083297917de0418dc08bc7020c73745d5810643222e9c0831d490e1604183848b77020c6b9458d8106340a0c9c083032505be041816e809f020c027458381062ef22bec08310ed150604185408ae7020c425456f81062e5a29ac083168514ce0418b388a63020c5164513810627fa286c08313bd13a6041886889c3020c3a044dd81061c1a26dc0830dfd03ae04180ea8993020c30344c781061752262c083099111fe04184c688cb020c26240e38106038a1a9c08306a5065e041819688c34e1420b949e837b020c0de9444888f020c4008a2c882b020c604822a83f340f40fc8e9c87bb046c59443c58c06181478083cb20f10c6652a946715b10b3612780f081cb03941548447288e0f74166852700aa08bc34286671c060c642ff83e91c563bb41ad8aeb0b050c660419447059a0394154844707ba149c34383c52946454c18c82d304a2034c45542cd81061a1c15484c91cc61a8c04182a901ca111c1668e630ade2ffa1eec0830bd21e921e2c08304360904731436ba6ce50bc7f6434b896205a21a4c3e718690d1e29281bb0c22566428386c70d9a14c2188ca5b16050b26a138b72858f03f42f181d0858717bc0efc0830da614840ef42c1858603f415f42a798ea0e341cd8e90851b0e448d34215842a3b0c7c8427b849e3014431425d810617b45bf4215842a3e3c1198f5b04b2342c71e425981a2085e078807e842b3fcc1198f5b0a3a29ac76585ef000a3df428f8e3d03fe44f43c18749042a14fc7688dcd0742030c5bb8f88842b38f47b38d8b1f19084612292ea83bf50a43fb95811b4d075632092d083730a3c13d82911ead06de4f4833b132d05669ea815910ae03d43d7934d058106ce24a87e283633554b588fd8829b14cc0ef413d81060b6c0a6943d0dee0c9c09e8df706461bbc37e802516c208d479d852324d657e425b83ff04a2096c4524183874e57ba0b9cb6f0496101a0a6c21b044656ea0a5c99f275a26920a3c517087d045628b803081ff296445c4083822a051c07f814b03321e846658d79078a020a0a5c0ff05da4ff45f041478466045607f9433022a03fc1a3834b028e36a40a5825d27e5052e116814b045a54541ea8da11a7235641898183068e0d240fd847e8297060c1a3834918b231346238c5305920c4c0fd8ace828f051c11a411581fe060c08a8847029a30ec01f814a829b1bcc37d86d703060d1c1a4834b045a31646268c831912311c35c831303a9052e62c8c7d189a320c6448235053a14cc302820d036232d208ac347069604540a3d4270829045607f823507aa04543458be11af9045612e940281ff03fc08a8233028e0d24a8a8ab905dd051e1198be12a2903fe07f811519960d241778147022a2ae20a3c0ff022a2f846654115828e045401c80ff06924fcc18682790cce1a14114808319ea2fdc1cd92010c0618143c941478692051a08ac0ff0692)))) (q (q (ReplayFast.packedGroup 6 0x12ec1c087f918e60e3c63f83a5878e11721c0c38118ce0e9463c83d1190a162400085250f0259ec0e0851d27da0e2c2fa8a712b060014484845b0f2a531222dc5890f4a076a1e3c39b071a2fbc1798c60874b00f4000842518da31ccb3187ef0f9a0e3c63f82c3190a1454a08835f08b62fba1c7c3991e7d0e0601e8001079232141e38c790586109463f8c6d18e60e6428792a92cc50bce1798c6707920e946424365871e0226044836482df354c26a8352810b161c232407d897e12ec1ca8dab098212fcb30400180020e0403e8c8507a231e2018c38b07360e346138c1307ce14f423a816e80030e040188001186e00f4639808518fe117c7f98bee88bf12fc25d936d073651ba000c381000259c222dc38d05e63182000c38100621034000966b0fde1f34639936d255e2fba1c0c3d507010dbe26084bf06dd0e0622d807d006200e46ff8085079638446eb845f1b720bcc1c08c2b1bd60e6cb36445f80fa00c41c687330f921cbc0fc92af18550e0626084bd05e614f41f38c2b07020e6c20b8bb288b701f41ea803908b636e46ff838b00fa00c404287331c221f241d3872f03f230aa22dc07d0742116c1ea8e1088b700c401c807d010a0d661ea8dfe869b0f546f540018716130425f8c6d2cda59ac00080330fda2fbc3ea83a306d231821a0c41710dd021625f84bb01090b261e98df5071a36ca15ac701273902d61cc8df4813f17dc23e84730d4a11bc2a4809e80fb08cc03e4089a32e343a042c39919621cca03ec08501e200c4117807d189259ec62d85f5053a02d42038c730ef61f4c39c8089071a319c1f38c6080fb00c404282b5068201f42fa80051b2a358c14b873907360e641c683cb181a36746c482f31b1901f60188085056a03c41a0829d00fa0d342fa8407081600141628359079635b4652866d05910d6626a84d7053a162445183e702c20d64b778ca086b312f425f814f14ce230c534434d80620ad4078834107960a7425e85f5081600146578dc716f212c4162814f14d101f6424877b0fd601f4b35966e80fb21243c187fb0f9e0a7407884bf09761ce49b68399071a117c3338571184e01f46db434181e212fc25d8cd30bea00146748ccd052619b41648c910682116c1cd92af17f10d063fa87eb2cd6109c67142c9897e12ec0a7845f0ffa03ea15ac03106820d3415a82c902aa0f1c633434d98f20f2c6e5434181e200c42fa8407000a0f9c1a08ced09c636cc39c838d1be90d0615a82c902aa59ec630829d0e720e3463942b5856a0b261e98c5a856b12f425d86bb094220243c280b507a630f205ac29d1931021615a8085006208cc127800501a20b241a08359080a14641a695c72d2a02d228cc4bb137d0d6626083fb035658ac127857927a62bcc3bc43418592093c25d87610d1e40b4a38886307f615a442042c99ada0f2c62a40858466093c00282b50062030c1178341010a034416440859a56333462a8d631aee021428d829d2c7d0b262c4824f097a12ec164834d0e7e15e4ae3835d0e3e538430386a107f628da1a6c34d17f2081467842c9818600c428c82c906b2309c6868bf88a33162412784bd09761cfc2bc95c706ba1c7ca7086070d420fec57b4359806212fc25682c91b620a3467842c989820b246d983d318c10d061278031098212fc1a08ccd0a32034415a8bf90ec233c4335820506b20b2466c4341849e00c426084bb056a1d84068803f068235ec603839d04062ba41fd8ae48683093c3b0851b052e07243bd87830efa1cbc3e7873106820d3610081ff184d0d06127876109820b241a081f910d636da1a0cc270f3a304a164c3e713710ad626084bb07fe0fdc51341f18e4e2442018c031191501362028d5309aa0e12018c031056a33da018c0311a7a07c41178e1a80630f2c6ee804d186207c470d80311b7e07e43ed87850bea462400281ff1b0500c60268c31006207c470d8dc52d860f9c69280192812373c70b404da55e00c60f88e1b0062259c61840318062385c15a8cf707161dc2018c2b519ee0e2c0f88e1b074e0e842f68c311b7e001428e804d0062360a15ac1f12ccd07e626084bf009a0e441b441f187aa322a0b8c3f701e1027e63b81f081270bbc18b916e80e73fcc016807305da024c431916f1bde5a7440082ed10c6534491a96651936487c63193ce81270bb4016807f2c82196441382f080e70944016c0d1005a092c03987dd05e20d044314073805a0bc4431856529ba092c176807303aa153443485a10bb620c48ee883b102a08cc29181f901260ffc25c88ff02e20d344f691c3138d024e43485a113de0ad46994073805a21a42b294dd05da391c11985a11cd100b60d3809304960b24119802d12be046c03981d109d613b48a5874480e7092c0d3800f008a47440b49425236213d41f5402d8592024c12594c1034e093c17681af1bde073401680f924b24a040c38317055a0abc238402d834e009447082c9039608b41198093049653042b280c3028a0d04447961910360b7412f82ad032e05a418a8137091601244398ebd20be00b4042809f0e9e1d0c6a8807290e7093c3d985550aae51c41fb83ff27a6591c439902c90374edc702881b040a3a7473e83131ce1206e878943120bd0d06176882685930b2490586590496159404981a705da033c1a088790a7e206a43cc1a7049e) (ReplayFast.packedGroup 6 0x117e53e873888bb08cc7c2845b87aa3b2221ec67b0c1e0132217c039006600fc70f4411a31e0e242a28d42881f5b2c4e243c7897226fa1dbc6c90d9e0d4a0b3c1a702ce05a21dac54d01a213fa1d2c5ef01e2000a088c6f10222102a1c6c6ef0dfa3d021c0cd3b24710de629c824f06f257141f492390dde093c37b82c90a72571469985092bee0344776835b1c562bac01f81c90f061f3c9b64379849e092c5b7436f89322bda1b4c24f1b2102f6216853112d50196032805b06f202f21b3c39b07323af21b2cd6f1e620e54718420d9e6a391a0cfcac906d22b1c0cf820d159a12641b3420d8e3e18e4933419f86d22b1c5648acb155e233c523849b1206203440991dd106e067c56686a10e3e2b04ad6894906ca100417682ef0a9a227ca1e8dbb041a2344907419f95962b2455785b9148e067c475436995922b2c38c848d099a204c41b8aaf0b720d9c56686390f8e177c2cc854d11b6567417695ac86cf2b2c55785b908790d9655f836514960cc45684365866e1e8a05ec0bd08090d661559480869b1c8c992434181a20ea406980cf07ee013ca698196859b391c13442c98a4213a42ba42b5861e23c20fcc237002a22920ecc6c70d9a1694396418bac46283a000c001245905ee00093da816b00040bd409f80022072044cbe327f5021669694e081032b7c0c5407d96924edc03d404d8a42144c28340318a4214f46b540098f4a1b1c2324003804a22f400184f50a76352c1a486c706a5000e45e85212c920214283400180060204044803100020024657966306ca1fb46fd87d503f20dbc1ea8c1f1a2a37fc1d383b4801300040448031000600e426084bd097e0e340268411081e002426f8d3706d101360448031071a000c01c84c1097e1fb43f787d50f9a50ec1b34001811200c400080b5084a02046548de300fa0d941c68c1b1bd20e9c02640898002027c05a808909ae109426a800307ce11d46a9804f0a820e1467080f1069a022404f83e7016a354c26a84d708ea013c1c2854119c203c400183590112027c1f380b51aa6135426b8475009e0e142a08ce101e2020400182b50112027c1f380b51aa6135426b8475009e0e141c59668806336bc0188089000601341ff80f107aa36e2026c089016a135400191b703b100c604f838b016a022426b8399006201346db800300020f541618db8856b0f5465d40b58006020405a83d3196502d605a808907fe118205ac09f0112000405a845d0b120d2415a8e0906ca36cc1f38c351186512215ac3d3000502d604f800108ba17bc01283c6813f0b34001809f07960f546eb80890002392425882c308fa076204fc0030796371a044c45b068202d41c08003000212fc25d83cb07aa0274044824f004a10bc4c583f5013e117c4c2408980060d0404e83d50702020400084bf09760e94012842f1316102c1c580f106e20b2465d8db9076e0224708852105690e9626084bb144e000c1a083d5097e12ec1fb83a5094211b45dd44a180060f2c0408ca5029e3632236c4bb120e02d4040800108da0edc1f394291b7232ec3c980890a4238421d2c00307aa02d400084a1076e0f9ca1483a48943000c1ea83cb0002375c1618dc708fb0e646e84341870212ec4d2409f8b8614942f885ed0b4e027a05ac381000612ec1a0824f085e0fd4250847d016a2a42250c0030702093c21783f50976261405ac3d308ba02d42f68e0888fb0274001442f898212ec54c809d13110d061c08001097e12ec250834107ee10bc54f88c5059a11741db83e9078e14941a4968b121211f2217c42f00060f4c6cc44a188161186078845c885f0204001814f02aa32ca1a0c081068210ba1c0c081070205a222fcdd707ce0e966dc838d1bfd0e06255845a81030204000842b059b000c1e583d31b950b2600183cb07aa03c46eb4081874a020422e42b991861bb41c04081874a0b2400085250b120d242148081059a17bc01282b916be1e4c0bf83e709b2101215cc003097e12ec15c8bbb07a602d470442b9849e000c26084bf07f24ae415c4081800216241a48525097a12fcb4580052b061b1c93a81710a6600941f483e71c9e17dc0408bb917b227c4ab340818002191c25f84bb279602040be89f716a22d945bd88bb17410d2629286cd0be216ba164c001229e384c164834888bb000c1ea83d31c150d2600084c1097a12fc25d842b08524f2c8c18bd7179e0fcc5dc42c98002453c001838b085610a48c183490591116e25e84bb146d0f1e290858908b629c434088990d8e13a21dac53f0bda57121c0c6eb08c10bce2748576809b0f9c02d804c85732a5c04e898683b3130425e84a3151e2ecc1fd809d1305002e2908da480070e0461b8001097a000c630845d18da0bcc00582b9056230f46278dd327d9002e0018c61078e0bcc22e8c6d070230dc00084c1097a12fc22f8c3d27da1f243e987eb03b2103c2088c4f09ce002c7098b3b076a4f2c8c18c6707ce2f3a001c4a10e5e1f243eb87ef18e60e341c08c37000212f425f842918da103c20884df00060d7a250c381186e0dbc0fc8c4328c22fba22fc381186e47b400042f398e60e641cd8c7f05e62fba22ec381186e10a400043c7870230dc1d2c42b00010e061c083a518fd0e061c08c730f9a1fe425f84bb073211721d2c38118e61f343fc84bf09760e921c0c03d097e)) (q (ReplayFast.packedGroup 6 0xa48f988d30496373416e82450d1a219c20483a101720eec01184271a410a268ba806125d60a2413c83cd1dba14fc125824d1b9a212a1e6c06125d6091411e853f03de0b74170917502fe061c0dd8523046649ac1948cc508fe05841d9c2db23450a2629f806103de0b749759175031e05fc0dd824507661484125824d198a15d4340843d054a0a24215962b08110a2612c82890536418a1d9d1750a7e01840f782dd038244e21b7c42b04290d2601f8a4885870d241618e490abd0b0e4fb817f248e00949ac8e49221a0b0c4fb817f248e0094257872326b20fcc72486d524a6113c5918cdd0a550d264fb817f248e009472494e30587190c449834c8573128c15c42b1a40613a2134c71f0af5077651a84531479070e38b871117cd05c623389a882bb59644d7405180a20e5457a863682b345bc6dd82ee827f20f41b78af881cf039c24a845081cf346c5e140ab85360a743e540939be20c3a01ac233006a024c00281d5046603c401a8093000a039c6a587a728a208bc068817100ca39242cc8ded01a6033c70681dd01c6056432c8e452a32094c158825f0d1e1a3428f83a10e1229c40878ce711a625ac0e980f9027e048c055939b14022e645d4962f162102ae347854d2c2e551c0ae80ab213105660ee80e7046600d404980051a961e9ca28810f038605620eec03501260194b0541c381e208bc06888270c82092c1d090cb2dc207ac1d941598c822ca2049c233006a001407880e71a961e9ca28822f01a20194724838b02b2070c34785252d1659f40ee85f30a8e59fca1e8c8d08520b6c8e08187012655f20eec3cd0e7a4a8a0e1c06501ce03c4a288d4b000a00d40ac87a7045e034472483a10e7e22f42c3824b08ca070c03a842c838715343af913905b6151c74c8fe90942254a0acc0f101a20e2c0d3824b228e41dc8a68093062e07ac0ac818302cd056606182cc806b001407880e728a203440328e490b3200d4abd8159046637b406981c32d2641dc09b91390d5a0f344d741c3a2de551c0e18ecf167a14bc16141c393ce151c54d415981ce1fda01ac0e70fee08cc00280e701e208bc06880651c9200d41e68e9b2b1a2644a1e85f2806b03c40678ded000a034472480e70e56352ca28822f02e201941c589c5006a1494b4585870ade563491792a326d21e24832897b056207ac3328187008e5a3c1eb40358b320b1408689c5018648bc01a96e10a5e4da4adc81dc806b218c0f590b51d12430478b90bd006a40aa073c00501ce00942d480f100ca070c21a40e7804a03c472480792a8e16a411780d102e201942cc823306920e8413480e71bda10a41ae81df279213dc29f83dd08324a0447c81588833108ca1e841887bb570c1ee4419aa8e11540c58a312b7216e496b94e50602381419689a884d316a4078842d038709a40e14349846600940788e4900f2551c2d485ad02e201942cc87af09120d2412583dd99d61ecc753902c8693122407880d10b5a16a43d783a902e2019472483492b720f7420c81f92bc1122607880d11bda258a1eed5b9164a2d021a4c6ff08590b0e22a818b24ca28c2134c0d106921b1c0d74159877a216a032c0f103220b0c002806501e20fdc117848b1c920e2c2cc84b728a21e9c6a5842b084e08cc134851f18de1a945c492ff2a8e05641ee8c25049605721eec0f1000a03441618e4900ca109c11784b71a9610ac3d3823304d2147c63784890742061c09f812325fe1a945c49451117a15341fb848b0b3202ac91b415984f221f2055d54701ea0f7425c8b2920420af444f81e104a61c240ae80ab140228545b58159150d02ae165931101562a2225cc27501250f76059843b20420bba134c68f018603441d483f70c12391c1c5826922de218c13c943d23064da4adc8ada8587001403280f107ee08bc72483dd0da612dca1e82c3084a08cc06883a91c921824723936905650f760788e4900ca0fdc0029547045e122c1c58599046637b406980cf14fa0b141ee84b728a2352ca1e86a702ba2f54612874517210f760c880f083bf23a42d68b570ab62fd20d7c4e90a820ea20aed55514f61dfca27854d0d1e18fa032c06501e200144788d4b0f4e514412581a707ee08bc72485990466033c0d796170d1e4d1c2a683a118de2e140ae9425274658d49e7415d8916057435a874503be1a9c5c89139154233cc4f1898f0a85077e1ee9312835f03c4067823300ca00144788d4b0f4e514412583f7045e14940ef8b310856069c06880c307165094212882726ba0ea44b186a724e22e44134406581e2001447880d10496069c1fb80c3091639241c58599097255ec161842b035e492c119804712c60ea45d3831504d201943d9902d2b722adc3e344b99c92001407888f107ee092c6a581a7091608cc91b84b91c2a058453e82c5026e279c8b78b2b1a9a263c42944b9834e0344061838b02ba0d044b1874510c609a2159c2b3138a264c9a189be894307fc84c448d81fa498a23ec9e50b4227a223bc9c50b422702224c44d0892047466e446188de11dc224804f19b9117e10f825088bb0d6c91c86691aca4eba22dc3951a5d0966230845b1f0a096471d847d0bda11747ac8f7f0736077c22f447d9f06143c764845b1f0a096471d886b0fa21e141198f5904064f42236c0c31b69000e001863128a1118676483d31f01) (q (ReplayFast.packedGroup 6 0xd842cc89ad136a16e4ad8883b102a1f9c17983fb137e05940d291f88bbf2ca413845cf86ba056446d45c1849e3cba250c53f04a208f425045a7a16208040ff8e308b1f1a3c4f342c781fa0b1c0078b8e87c3127c480433dadd6401a145c6d702221b62140c33d0b1d09fe145827f052e0a02042c08514ad08ee0cd809d047500761808555003a0d5c373968682cb05f40b2848b00f2584cb0a82b486c71a8403c88f12c262554049416582ca271424c89be82cb2714249836302fa0f840b289b48b4b0c3c02641658b4a4f0c4e181651382168449689af03421b0437194e48b4b4f0c8b78165821a05921f0c89b02f905960b289bc86c727140be848b092626f409b9692841f04340b2417d932605f424f89c482fb16944df93610916264c24a85a702fa26f415c89bb136a26dc1f089c30992115c327820f06c626ba1f0c6a110150d8e32384a482fb26d40ce89bd057226dc49689bb013a31740be83f9258e26e41d580a906c64ac41f045a7892a26f472488868b4b126c4c94595a5d21ef4970458f8e1e38b49c544c7898e1a8c34985c11745161632c864106064f1a2bbc863061a01320b7c16f22dd15c63d68d068a8f48142a3455b8812547c20545479c5e0f5475d4545845a0b122a1ccbd05810a7e0cc8234850f0a7c3e58215050e3dda14fc54320de0a7c0fb4543850a2d622a0c73b29f20a3c27f4539a75e2e0402645358d56333a01ac24f006914ce389923e8107061c04140df8caa037a098c1870261021604285ce8a63009457e40918c1e0242210c65b0841070e38d81c284d318e413440658bda0192295c3ff06f1149e29192588a3717a4293422981fa08a228cc7a91809048609083528183097c06041338a421b6a098c1330261144e1768b908207040c9f844bb960a35c214cd16f10c6097c171428185020a647ab427f8f9607dc13f828a86230c4478884ba8a134c5c96b450785da45bc4318501a45649b4330865d1111139e24c954c89cb23c403c84b509c3584c18744df8e1e565a264c9c11386154c4db44c1abca532a0aec15d13b512fe264945e897b093c1fe807e870b0434160404f87ce101423a8d5309ae135402783848477168411d44bb836e2cfa25cc295051e0852250c23514fe4982046c08d091345ec11a446d8b1e164c26241afa40606ba233d55f11d1114ea7796a488a327ac4d9441981ee5b321eec2db07af086c11a43cd8e4a52ea1cbc5fb295104b612c812d00763b721c8d38704364bf20bbc8750e3e18ec37a853b02ed0db6517804c86ab0ef457d83be800b093c002815886531c441aa94c885e726b498089b885c30e7c91c4293a2da16541f5428dac0e225a144c2c51a9a1a3c66f427d8bea2002108c2152afa0a5413f8fc883bf391c82440d5838239840ff82ed1d3614fc01282110a420a2474e828d04f20a5413e82151cea1844709914f05be077c28386ab09c20352146c5fb0a420ec476842898a4214fc2f791fb17b61614232421183fe070473082ed1d3614fc74f8297042217bc1d895c4842317ec10883b10af2199c74e8e9f007e4fe41e886031d32109c74a42119d3e0854108825389ca3a72108c53f0bde147c2ba838b17f5035629f8521004a184428382530a2e51fc8e684650d56384ca44821501aa0a544eb884513b2293c4f441df8a7e148401286110a0e07042c78234838b070473091f51d0106ee2ed921b200d064613182c082b3064408880250da21b2c36981bb02b252cc36586d1032206ec088802517a2218a0ddc24f09d257120b7c43b05dd04460888191095e013408888f102de06ec0128bd10b5a16a43698c7b145e052c3798ce5066e35349448bc6822306ec0128bd1038a1b2c3698110838b1b2c3699248837717bc36886cb09d2009436981de82df1b44365838b02de06ec28f82f2837705bc1c5804d214a16b42d480250da21b2c257840507da17dc517416f804a2f4436886cb09d2147c01286d32072156a078c6ed0dea1bf49a38534810b0a4c14887ca80c318e4042404d80c23a1c06891950bea01340e2919321723c5467583cb215212bc538404d881601348ca406180d23c548ca816f00c203c20b7c1bb216e46542f781c51da240a4034816f2b863f6428e85010ef61cbc1cb90a107220a34236949682df464c0b741bba32a08cc0dd41d78bea00d20ddcfd9037640a402691990ef61cbc8d090a91b8a42845f9836d1a3a383a0ddc39d0096074c8c990b9046601347ec81d701862012026c04d01e10186743824f03760e2c03041bb838a093c8ca8ceb079608bc854804d161216245388761285201e491390b70d1e425ca65960482df08cc85c4061838a0e441ce90a11dd242da026c24f006a4652011d175009a14fc03081ef05c208449e3802305ba0afc1e692eb049609348f9828902fe061c0dd840b071615b40b78b870652224492583d682df008c0b742118046013429f806103de045c08f92eb049a2fd4807917500c20a24975824d0a7e07bc08f82dd0046013415f854d1106493a026c0612c9a0184108852100c201343408cc4809b0b841a9853f037601342c9860f0046234c0b7c16f1fe6011a1ebc2db184905be0e583cc804701848f980230a7e4bac125824d1b9a08d2070c3f302dd008e8ba853f00c207bc17091ed25d609344b8852324b24f1c0dd80e1008a) (ReplayFast.packedGroup 6 0x5440eb82350436384c0de80f390963b7203bc05123da05440eb83f7046a45b4776405182a2075c0128ff3000617ec018852124b2033402880772be608b476987ad10ce1094099928b2a56072c30b80f304a2054c4c88afe82a704c49f84077819a3fcc02883c904b200bc158815103ae0e2c00185fb0062148492c8fb31fbe3f4c28a835f0f921cbc22d8fd7084a29d2028c2b102a2075c1c58ff3000617ec018852124b20334164826d00a238dc72d82910a2a36f494781531ca6109472b4051869208c43e8835f0a2a57c403b8f631f823fec02887470522402c3b28d9b084a405a118c3490ed21d2c6f98607052208c407d8fb9084a57a2136cfe31fda398472680330a2a09b41af42b182a2075c1c58ff3000617ec018852124b2033402682b105920b9418b90110a2a10ac7af8291251e1094804431782a20e2c7f981d7019a013415882c90bf61484001925900620b9418b828f2de10c5e72a828f0e710b9674b904105c90b2600182c922dd0b9687385151fce317c1b742b182a2075c15890e707a2438a158c0cd009a000cb5b82b085930abc0de42b1819a148400185fb24b20134012825505625a742bb42b18a420334001804d004a17ec92c82552b1a2642152c37728fd09b68f393b2828f40ac85f81471fb50956688942b06b108e60eb9504837b17ec00180cd0a42146443141b5843a30fa0a8c0031a6905264cf8a1f1436281c511819d02922f3468b8254829343dc50d8a071446053c0a88328822f0064008945e822b496498140038bf6000a07ac0a70ede08e43dd4015939651ca001c0150006009434085670dee10f407a8abd03ae0334a6b4015802a0944001811503ae19ec34080cd07ee1e44a6b411581ea2af2001c0f5157a1a0416480f5002a094408a85210aea05243ee864101a214f406681170d42000c5d68b4915fe4274212847917d1052633d8681019a4f241584115802a094407a867b0d0203342908115192e52a48da864105de000c06980cf2b521dd41e194d6822f03341bf4115804a005412880f50a42159c865826d08ca0454320954a822b0c8c1fb851a81eb005433d8681019a207c07a838b0ace546430881bd120a15bc307864104a203441ff83f7022e432c29a936b268e50f40c3843b12be4744024884f0c7204f42f98114822f18d4741811705d1045608a8e9881eb190433d80cd0a423b4417481172d9a4abca548681059200545d691870d460c6c12880f523da08cc0e88e1500220f0c56e838100f503d60018234802b19ec066852101ea06d400a8ed12d9a0ba40c78249043605220dac1f9048a38820c0c0bf0549005607a8567030206d40eb8237002a148430881bd120a07e411a8535055e43e20dac0cd03ae159c0c085210cf608dc00a847f05ca0c5c122857d11a61d7c11a81cb008a50940c4c2db15b9060611b80150cf61a040668521087a183c1228cc681eb08dc00a80cd01ea0604865850508c9060607a80cd0a4219ec11b80150ace11fc340864111ce0bbc30781d71ac2424a07ac52104963b4407a861d080d03d606685211da203d40a4c641175903d606692af0a42092c3408ed1030219ec0c493c9019a4abc0a485210aea14f41258ed1056203d415d815d088a084207ac0f506fe102c47289912b5605940da424782ca57d20c4c5210aea14f434089ef0a2618ec15882a7132223942054181846e005434080cd0a4247b4119822d0496091cafc8ed10aea0b24a548dfd0a7a06240c0818f032a178431183210c5a005434080cd0b8e04cc33284730561188e1578baa8b8f0134b1582670255091e116823323da08dc00a867b0d020334290856708fe18942e38189031e06541238623087a1984332c99121251986066862d8c8205ba312c5212c9a003c82c45c7846e005406685c6822b426487681151fd111fe31681f908fd15c633a88511aad03362fd80cc8a7703f418740cd8cc20334290868524b237e42b8819922a25ad4a3f80fd0c8e14ec1fb8235061a01540cc916d008e18944c88adc8cc31484342925900aa00948a882512d6a0c34a3f950d01fa0aac9dd818f0492087402388908cbb14844504571a2a20adca12802505561a1429085fb0ae20c321acd5dd243103361ac80cc879305240eb895c8293000c74683d107923a240a48e848cb7013c1bf4149829225722f6c3d51c4905262f681488c7f3a348ce902e8943220c02643e38a3e0f8c29184ed09424bac00c822b04691286291851f18390f8e29f805d0d46147c2768ba307c615e431f88db0a46128411a83f70496034c8b687dd16c603dc187864384f248c231fc53f0a3e1a8c2768ba307c6201a31bd16f06d9163627b84fd09de16346b34631804e20ec9d84629893623320eec1dd144502b605380ac890f121c3a990d280c327045598a45156e3992004c71f00c25714ae3865500121a32030c02517a2018203cc0792c29187610d93028bdf062499640038bde000a304c11b29ad181e12c8e371eaa362c7af460382d64704a68941a8b97267483989928b8f14141244583831206042c145058b8e40e42e588e6847347746f3823889e3194c28284ef09ee567423f86291abe13c4ae343bb877610220dacaef15a629340da8ad88bef194c30e45f1801e00640f088d484d713f4135822a8bd314e4179c68f1385069612789c10496))))) (q (q (q (ReplayFast.packedGroup 6 0x142451c40af8016093c2d087ab147101de005824f046a092c27d94932d3d01864e085a11296263c5714033894602ba005c07702a20bbc12783ff0242071c06883fb006615e40058061035658ac0bb876129ba531c0c685a110d1054612783ff024200cc05085788293154c2ab89c2824301dc030803307fe0fec06888410ad2073c4314077824203440198061028e05241cf807682930e6474541218066013203bc03301a201840a381511d1501861ff8061006601dc0d5824f28e227bcb1587612b2101de030824b07fe00cc068824f022a13540ac8d4b0466571403b85870242028488989b6824300cc08a806102b20484127823309aa01dc2b781491faa597cabd414987fe01841278d4b2b8a08bc019824b01a226dc7238e9b03d60b7c15e807c80ef018409083ff006604540ac824f1a96571411987a701a250a4ac289b700ee0f2c5a78a208243018401983fb2892128c08a4061849e0ffc030857900c200cc0d583ff049e51c44db89f7143e130451185a1218503be6d6800f2b450186030803307fe27bc050d5910cb200c49e3406180c2135401981ab07f6535c71f80ae80c30ffc01981ab2c5651c40304033849606ac1ff83fb029200cc050852b098a03bc1829005250225b418e882081df06ac0a4962b049e0ffc05081c70066195c1fd84490a56131423084f3295203340cc80fd060627dc0d5842701a2011c1fd8d5304961abcb5688b72aba0b0411a89271806136a050c149035658ac0199675084a460c050403383560524b158727006603bc29584c508de033c0c940ef87f60ffc0d581490e4e58ac01980ef01a2210409040ef8a1a0e0c077887a82430fec1ff81490e4e06acb1580330332034471f8425015e53ec07e89b7012f349c42b403387f606ac0a487272c5638fc0578097278613e40cc824b07fe034412792391c56215c1cf826d006614341c18387293229dc18e864100fa2b72057cd5308ea0efc3db8d93032e006401081208067092c1ff81490cce066417683fb0996034412792391c56215c01989690b4207f45ca8bb7163a07c454a4033833233e4019850f2ce610e429b8f32812f052471f93c309f20664176824b07fe0fec068824f018614ac06694a9098a10cc1de86951c0636b41358e2b1dda46741368a171392076c057809703662e32136cbb515262f0458d8705179509ae0cc80d10701052618780fd04f20c340cc824b07fe0fec11a916d02920aa44b683ff049e15e40688841246105261fd80d107fe092c0cc830f01fa08d48b6826d061a093c2bc826b0c3e0aac4b6936110823cec251814884db543c187426b87fe03440cc8067061d09762d0850883e302bc04b400bad22002c0f8418d93821684a6340dd81ba063212ac29d27c908c62a4805c842f0774988848f1435076e8bb8a8e837b09acb64827482e70bf45144167938a0ce44d740df893e1422058c5fb00ca535c06f80b10af1037e2f383e902e502c608a806529ae0e5c451804f009a051c2fd80312c2e059c06f80b10496065c07c81bd080a091c1ed81af2bee14b410b8e251e1e076c78e421787aa4e7c85390c703b74db48cb8e78837b13541fd81f1113e35a206fc11500ca059c0189617072e535c0a3840b080e13541f580df004657dc079942f035f46b4af8416781a6135c2054065822a019412e4147828e38940a8c39b0099051e1c58115028e196c85741478716097408ac86703ae02ce03088670bea02cc28f8ed1100902ce1ef806110ce17d420383e707b608cc11780b3083a059478b90a3217a414c7ed8e891c1e1f648c440618496219c1ef8147022a08cc01a824f018602cc03083fb048e107428f8ed111520f4c7ed8e89205614748ce406190ce00d420283df2892051c08a8233045e093c05985890b324d8ca1e8061083a00c425281da80c301844e08ad92c0a5aaa0a3c035049e16241f38c6b2582101439185ae822b0dfc059c0d1042e219a03bc5a71e3101467e190de806301dc13c80cd0a42000c2fd92590062534402881c1056205440eb838b1fe602cc214842510c60f2428e8259028e10fc76d90268167000c2fd8031054a054203bc0030bf600c40a882a502a2148401880030bf603340eb925929a248642128866806301440a8838b2cbe0ac400180310bf601dc0288ff30a42496406688830316179419b81c52b7100c603b805102a20e2c7f98521000617ec92c80cd016612bc0188115079214740b3864b28564a2c3058cc682cf09e4b4e843f1322409a08ac0310166135425184af02a200947f98521000617ec92c80cd04aa5a740d7947e8063054405984d507e6000c03b842b095e109401885211a2209e41d88050806301440e08ff3000617ec018852124b2033415d92190baa04f457f40b382a20fcc02881c103ae593c79d40778a42000c2fd925900623fcc05981a9096201dc0b440b3801e000c2fd80310a42102412881150dbe45ec25583632b1a4a32007c05103820ac40a88ff3000617ec018852124b203342a6824b01a60ffc0de8a310462059c00780b3086210aca12416782ce10acb0f423188aa16e40c5954713c21d54147886311065a743238990837b0544061805103ae0e2c7f980030bf6148492c80cd29a2218c1e4851d0c7e46741ea8ef0826700948104077821610c2028c0770bf60944066805123da) (ReplayFast.packedGroup 6 0x1b7411a84a901670ef41df84ed139901de0028093003e0c3c00585310809019e03380770166007c0058005061e25cc50c801f15b902ce03b8093803e535a03bc01f000a01dc13484a9061e219a03bc067003e001400580d122f61edc0388305061e024c38f89730cb21ec450c868b07ee0f9c0088a1d046a498c39d4071a2f6007c433807108ea489c1df8011077a13b400f88670916001400580d104964f8c22181d1035d01c600580d107ee0f9c1bf8a1c80cf007c2b540498716013c42040358716178c6a8402d801626fa00fc01f0a3e00d41178199000a03441278d97038e3b44016816f0a26061c0bf818f0d4e00c4b0b8326805b007c0cc8064803f00d4005802d0092091c0cc80d1003d0126016824b000a08cc01a819900160344127916f2aee06942018541033d00b61258049000a08cc01a81990b32002c068824f1c8e3a6cb40806722de55dc01694050cb2100c2a0954715560c42033c005046606640688e472d023a6c12580d3019e08bc01a84ff00ce01f403d8b4922761be2024c0050466034c067822f006a066406882ef0496012474d8e4700e25a040f584ff09ee458c03e407183320014177803500cf05640594049806a066400280d105de26dc00fc1a509fd00160388647000a066400f838b009203f4321401f80e200140cc80fd00920bb4358800b01a2093c00f8dad1dda025c1ad8add10ae2704123855304a9007e038801f049e002c02482f7000a066406980cf049603f411a80d1085e236c01282790b1a15e439a86870cce0c0c351831f0fc615cc776835b078a4fe2024c071000a066436e80fd0092013c03382690911019e0058005033203f417680d119020c34033953f055201da024c005033203f41fb964e800b01c406880c301be00141c580350dba012408d885929ae2574aad812b2d7a07f4025830882570fdc125807109524f8a08dc3f7006a01c412787ad2bda535a024c071000a00d436e848b07ee04ac0e680df0092002caa3802510c6046c1d0827b25020ab425485428237093c3d9800b205a47e440687e101a204dc0a6835b023619ac4e1414d849e1ecc1d5824b029a15540a8414d93864f4c99c81e4826f092c00a400581be01c4068824f0af204dc3d9886328e221040a4856907ce215c0028778826f093c2bc8049001601c4aa3804d209231ec2e0814b02fa04dc2cc955b0aae2942095c2bd058a01c42e7802501be092c0bb812b0dba08d40388fbb049e15e4038801f0016034417b94c103be48e2095c071049e037c2bc814d001608bc00285a9080a10b40879503025653041f3837d166e321a095c24f0af201c400f804900160344095854b1e6a28ba0bbc24b01be01c4068803507ee1b7411a916d091605dc4b1845d138505de1fb916d006a01240059547049e1534a6b902d002a1eca06fc07109e205dc06f414d8b5a191206fd59300e3037c4da80df138a037c02480710676264a038c0df00e20124979899281bf092c06f41038b422ec206fc0710092002c12781030e32037c0a69547034e2cbc4c787c1106e073c00e92550a661adc4e941cf801616420d3c7190016551c9a881a6829b037c0388049029a4d4402480710206037c0a6800b2a8e1c640d3c4d1102620dc4e385331425053618095df0c264c4206fc0710092069c06f89d32632265206fc14d02060bb4024800b2a8e01c42dc939b01be51ca0d3c9c7020601c40248a150016551c48b414d80e2040c0e7898f034e0fdc024800b2a8e053458a96a3161905360388103039e263c38c80490016551c2688813106e20343f091dd034e0fdc01a838b0cce03448e285510b7223ac5ba8b9f075649146ba814d1c55073e024939b00e1069e024800b2a8e01c40818719273613444098837131e073c0d38b94839f1c64005954709a2204c41b898f034e245c58541a79926271a081c071049e01240818a11049e2f7c9884103849e51744d340718016283c00580711479037e2a6882680e301c4024800b2a8e040c4d2833b01bd04de00594e5200616dc2dc855704962c7c1fb8b188207168403840fb801628f2038c24f001628e2024c1a701a20434a1293f1026e040c0388049033203f40468096809301c4016810301a2076c0d3810d062a01249f8814504f2030c4788259007a073caad895d29ae03ec6ad8763076a51aa0e7c0cf0016034412780350466073c2028e472d02266a038c26b021a385403888f1291d01c606881db034e043418a804927e204dca1282790186066407e80ef011a38ac0388eec82a753741978450820704349f8813701a2076c0d383152496509470a8025019e092c018815302060b041d081830a8607ac16f892684d704349f8816901a2002c127826b033200d40ac95050466073c5848e9b0c82412486a426b821a4fc4a128169034e03441278add23620a4c4518d5b07ee09aca5488f10e7630844b4802d22fd04c6a498adc8207093ca5480d103b6069c1258103082a04c4afb95c5046909ae07e829e81bb0c4c06e41f1846a561ca138ea883b7072c67e41cf833258020d5ca23133e281c3d58a1c8327002c29c824b16422faca7288eb20590636127847682fb225424d832d131e141c702415193724ce44d6412b81863ac44ea817c815f002c05781dc82433f345a240af80161e64512824f2a8e04ac057849f0676)) (q (ReplayFast.packedGroup 6 0x7c11a8015001e019c002800b01a21cf4aa18e230752348c56e40158496007c00280d1002a012c057830f060a526432c8083009202c40c3811f05a60c9401a80c32b0e08d45968cc901bd030e025801f01a20014057830f293200541828659010602c40c382d3064a0124038914d091600d4ac3802dabfa00b201ac005015e0c1400a801f01a20c3c32c80830162047c0c380490096034c03391ef018613ac06f803516924692058c0d3019e0bac05894590df2318a041c0e301a6033c12580af01060014b4080d1009621041d4801518a2007c18794eb00ce002c127823501d601ec09840eb8df2509c17b40e3800a02bc18296812502092c0698083019e005407191ef008a485c2778767194e25aa024c049000a012c03880670016093c0b2806081bf00140578305009601c4069800b01a20d042f18ca310824722058c24b01a6033c00f8005032e0bac64f8235294613f420a4049803e034400280af061e0c1432c804b0496034c06780b10092030c06f819705d6327c0f840df800a007c12580af060a02c402480c3009603441879499030e0b4c19281f081870014057830f060a196402580d3019e005407191ef242e13ac27787a1030e0d02058c005015e012c068830f2932034c067801501c6019ca1f822d242e26c49a38d608093009400f80d1000a02bc182804b00e2092c06980cf00ce002c02480c30162572a061c923023e401464f819681631e640ee86bd06721ae45b487f08093034400280af061e0c1432c804b293201c406980cf002a038c12580670016093c8f7822d008a485c27793470f4240148a688d30f3207742458049131e16845e240af81a2007c025800500e2092c0578f350162030c033818c81870f549af40b19d1a430cb2e85e8815f012c347800500e20134033801f0016093c31b818b0eba28c41fb85a1032501c6176868f22dd012e1258005049e012c2bc8071015e0bb417785130cb203da057c071000a092c0578923060a02c40688146816300141258071015e248c182804b002a49ac89c89da815f01c4127804b0af2199c0688005002a49ac217824b001602bc02683050cfe4bdc0908b3522022304a5340af815e012c033800b03ba01c41278579000a0054935824b003e03440a383050cfe4bdc5298cd1298d02be005804b0f32019c0ee8711049e153412595b506ae1f0441b8a25178a100458c4071849e012c0e38005002a49ac12580d3019e007c00580d1293a1a9c64f819701f2047c1698071009a06bc651407181a6001400a926b003e093c02581c7019e1a9c64f949d032e047c348824b01f215e400580d12aee529c03888b122020a5c0cf4071aaee50143cc82cf1945012e002801524d6034c06780e30496019c00f83f7009606fc11a916d01ca024c8b782ef0ada159c0de8add04423582025c005002a49ac025830505de0fdc00f823522da024a025c3a1000a0054935824b00164a04025913900e2196420c4071a2de1282025c01f01a2001418786870cb2012c1a985670ada0fdc41f8667002a49ac2178025046a164c48285ff06b62bac9fc8eec80970fdc002801524d6007c28d8234802b092c06980cf00ce007c002800b049e10cc0758435002a0c3c182804b0d0e01c41fb83a1088e4a049e787412d5204f456e4071800a0054187804b0d0e0c1412580d3019e0de406f87731245012e025824b000a0054182892300e20c3ca758659019e034c21980eb0016101405793cf09fa05840c385ef2d020baa057c24b000a0054182892300e2007c176843500ce002cb5480af247101c600f80d1000a005418783050cb2033c069843301d6092c03383a92d02012c49182eb030e0d0427b8a5f279e2de4b4481888097001400a8305086a10cc06980cf00ce002c8e082d31c2a2f540cb4015886a122c219824b00ce007c002800b01a2093c06180150d1e1cac8b7804d00960e2c1fb83a92d020b341168603105626bc4f38aa111061554359885680970134347836d19ca14bc0b5882a802b0054002807105de034405840158866005420b800500e20bbc12587dd02d6007c06880c307160fdca6b96bd12ba02cc02580ef01e609fc72f4015800a01c4177854d019e034c21980eb01be0fdc00a8163279e13f41de809280e3153406780d3086603ac125852f01be00540b193cf28a6057a00ac4350916019c00596a90126002caa383f704960014a02801500e1037e21a80cf01a610cc07580670016093c0e3837908e24f3c2b996a905ed01de2328b7880e3002c002824f14722704655807129be0bec4f2407180ce0014127952f036d019e002807100ce0c3a038c00500ce45bc08a8067000a45bc00f800b091612a4026809322f601c411a898f01660fdc63d40678c720014033916f00ee019c1768b8680ef019c00282ee80cf007c2b5807707ee007c002800b01be019c4b9830f18f60132033c0df00ee0fdc503811b01be019c00f80d1029a04ac09381371d820e6c894414d80ce001433384590b49049e08d80df00ce007c095800b2a8e007c1278a13142226744fd82690e3247e41988127141a203c34d91d711ee0f3c37241378016551c00f824f142628444ce89fb04d21c648fc8331024e283440682cb0d364a7a095c919093609a4545411b81be00144ec40df80ce007cb2186dc80ef007c002807722da) (q (ReplayFast.packedGroup 6 0x3ee002840881f300144c040f7800a24fa077c00512f1036e06d908107aa3c02071c04f040a00e206acfe104064312067c7a90f5a4964adf40c980620f8a00ace470062014474780151cb901468188050807300e40718e4c8073070471380c9007203e474d40398192013c06787830f9e389c01c838f1d2d032607b83a101c6393407d8e8101aa03bc06440f79c4e00c474f85fb01c6393400280fb1d02035407783cb01ed03ee71380f98332325207bc40707ce3a4a077c2a711bd03ae116932e81c708cc12940df846a323ca4940d3847a0942067c51123324f4471340c980623a7a061c2fb22c1012e50380c3143a001406780ff00960bb41fc80d101a603243ac87c1069e355c03d830314410326064899e81a703441fc8005019e03fc02582ed01a61964181899f01be0d3c3e1875b0191037e2fa84c710d9034e2fa804b0abe0c3a068c0051271033e06180ce8097030c02580cfa6962872025c0c300962872064c067142d012e1fc80c90cce51c400280ff1aae1f0c3ad804d1c3a09340b88939013a012a064ca2101921c94b4b40c98cb251c433186ed000a0db40648a21144601348db80ff02e2355c19d87c307c224e2064c65928e21964331836d0dea17d41a640c38186033c06488f101a5033e06180cf0bf6232a067c0cf131e122c06880c281a7033c995898f0996126c0a540d18bea1382067c2ed28e203262fd8fb68187288c06194711449030e392865901860bb4abb85fb1801030e5128a228097012c06440ad800a102a029c19d00a6165419d83cf262901fe00288b5045e075c0028243048a030c03f80ac818717d40eb80b1800a101a056c1d70bea066401280b10dbe102c0568a71131a129439182bd18e2137491388e903c62ca2056c19909d614942d682c5057a02b416e94c2815b075c0cc868f108202b4a388ad92a521ad408a40b183ae0664012854922aa4b8c22984670162149416280ad021a4da2058c663033217d447d840b0df61c9c058950f26d102c62fa89c10332013c0a494710229029e00281d7100901ce1938321055e34b2027c04f21360664053404f8162013c17690f10bea3ca403983cb21b21624a1482330511013e05380c305da08cc74d804e81874abc0eb80a681630f54794404f9e52013c1e990ea815f0af46a6858e80e743ac1e98f28809f013c794823300e5013e7f58f290856029c87981992136237c1e5838b21b2013c2bf40ad9a9a0bca053cf2900e70f548784059815e01647ca83a7014e01cc47884bd049e01a4494824d015a02c41df83c10d5245e2058c5f529ad02be02c8f95074e029c1c585f50cce0934a1b868f0caa4fa497783f1025a556c13e80f310aa5af2053c5eb0bfa024e8b782ef242a227a039c3f51f290166039824f00b259942fa9461049a24a415d92ef27be08d427a825f045501ce08680a7058a00c4413824d11e202bca68969d097a17d41278069015a01cc0498dc2815f029c16282bb0c2200c4126824f246a23c47ca84bd004a17d4034886304ee04d49b580af0dda0e8c056942529b61782057c863049a23c47ca84bd049e01a41d180ad284a113a053cf95049e59941fa8057049a1ddc11688f1014e07340218827097a17d41278069015e02b40398dc30532024e81695b902ca024a056c04d127a062c3ae80ad08a902be12789290bea595c22784210dea16fc8bc83be814f0e9c7ca409f84ee0b02049c0930e3a1c3c5714093899a204c40c87590f8a068c06580a715762acc3a68ab0812316f424140838e460a2a033c09d26a9003601286c70d9a13a400681d88097029c0548b16806b14442ae402d842206e412c829b050a3f1a010c021002206d200fc651013d00560f98e6a801f5344005c0fd046900160028ca70069001612580050096002c79a94d105de00b402580050496002c79a8035002a003c0698067003e034410691ed250e3584045400b806a005400780d3019e0014068800b07525a0404885130c22020c353409181a20054007800b07520fdc1aa804b0125002e0258035002a003c06980cf003e001400580d101222104b4080830c6e18bc3538513009a0e6c4ae4091809600d400a861f00ce00140059577009a1e640ee80831692085c5df849306a1020e70a81352b4d012e002830f002a19f43418035003e012c2458c2d0f6e0244b49404b85da092c002800b049e012c4c780831472263c2d089cf13c60ce4b55408380ce03ea025c067142a005430f824b049e28442d0870d141a271c34b85b923fa1afa024cb33002d00b6033800b027e00b201ac015001e019c00f800501a200d40c380490e7a0b6c0258c9f01065a041d4884100f5020e723830f060a19f4175404b806a0014033804905b6050400a800f003e002c068822d24264834025807b1082101425b8b528097007c002800b07ee02cc4278f3a809300540078067003e002c068804901160aca024c015001e0344aa18067000a002cb4083a9009100d600a800f00ce001400580d1006a5a041d48841009355dc0d5403581a6033c0cb8015001e019c00f80050016034401a822d0a52012402582db01161daa025c321064e344416992148093034c0678197006a08b400a8067003e001418295a905de0c841d94035803e08d400a800f00ce001406880351c8e572c18282d305b65a248bd8096806b) (ReplayFast.packedGroup 6 0x48e404988270ce20764431902d13864a0449081e503f602440c5405981be01641fa836881bf17ec02c80df07ea4abc1f3884081bf01642fd83f907ea0bb412582232392093407e92af10c20b6406f4223844617ec125805907f20bb41fa85f51a7e288c06f86570f32289450e40df8446093412580fd0e4a01642e185f501be0d4a125c0590bf60f9c1fa92af0bea0c146a7804a844701641fa85fb07ce4abc111830c8067135c01942239082012a02cd16d00b21e7a10bcaa30071016602c80fd0166085c00883c10d5254b418783050e4a131430290aa842f016407e8c4524c60c3c18287252155016602c83bf022e018a0d9c1b315510166031916d287a17f4021821700b212f4111847502c612fa111c5f52285085e02c85f5042e15ec4c84217808617d49f3895900b22642102c49b0679032e05280ca83df3f7c7cb873882e727740b98a0883d710448aa41e9a33e05ba032c5ed1d1a08cc2f68e8d009a02bc72587390732019474541df8bf625c20d9c547040a04520d8c66926da51b423141ab908202c48aa81aa803f007c42b41ab8c3a05ba0d4c09d0151066e921844083031554a3193cd0dce2f4a054c0a91a5105ae373875481cf01bc0b0400981ce18e40048d310d3a1a7c0b5824b015905ae31c96b9001306642fa800882ab227c1a98e7f0446067208cc4c10991014e24a805280cf066c033411383ae1ba2088c1a1140d03b62e6818081cf075c29840078332001a057c2790019029e00686c28107229c0f5407f9052359a03ec14700de2712038c5a11421007e1708e2a800300041f98a07003e46dc07f899d00e22854257800107e6281c00f91b701fe26740388a1509b205fca8b83b9035601f450986391ced01f6333807d259639da03ec5531551007e00083f3140e0ae45068723142a007c07f899d00e3047c2d0809d269226d200fca070e4e284c2a98723142a12c42d08493003e5634006401fa24244ac7f9839b1d75000615c8a0d0ba2282403887230e4e28545098001096202c40eb85a10926222c2eb86692241000615c8a0d00e21c8c50a86970e4e284c3768709141216dc08f80a901fe2674094801f081a460c22689ed02260d0c328800080e346dc4ce8071142a047c50482b9141a02a434b81b280e3174416184af2581007e15c8a0d0e121c8c3938a1514261a5c36285b7023e200c3dc87e507ca0d8494089ed0686007a02ec23300fd00360eb829900ba00342fa81991c9201c49e386552b8901c602e85f51c9215e202ec07103ae4abc0eb8233001a12b40cc868f00ba17d4117842f227202bc4f38b47036207243c187cf010601f417f8ac302221072041c68f16d22104573918f243201349b68e8a801b020c2d485250332003412982a500ba1b4c36684d902fe437490c8114810717d4abd85250bea0664152945114e2162c0eb827d18d201c466a80b080e317d40b7405d8466020c0eb805d00e2552c0cc827309de17d40738ed10d1e029c073805d00e209cc30a84ef09ee09bc0b58119089a330c0c3823d1601039e02e807104e613dcaa585f50332039c10b868e81cf020c02e807104e613dc0cc81d7255e49840ef92190099020e02e807104e6552c30c81990c2a4f1c90c85f50332020ca2840a7a4320db2038c0a701da006c02e85f504e207bc0f4934f1a9501760eb82a503320abcac8805d035209b403892af045e17d415994512ad609d4a1e80e709ae0a9a073c0e70a06550c25d8b6902aa0a744cb42b3854a0abc13681992b2201c4159869d0de10ace13685f503c606aa038c61127060d1c27a81aa80bb0a940cc82af2b22017430889f72705017602e8199054a4abc15795910bea01c453e815d168e3a2a02ec2a504da0b742fa89f71a965144159805d10ed0ace2fa82a513ee352c157807104da0b7416f910d23a20174122865f06a613540cc8114856318ac4db42af833202847a241e383c605ba153c4e3054e279a097c12f277101fe03f80a6854f2a6c552912d0cda447a152c5f503ae02b2151d1a902ea233214cc5f501590a5e30686ab288509c613782710036488a06dd29101b2036a075cd651d7a44141ca969e800b001407540d3800a034a012c02508350a4e00283ba82bb00140ae4291800a160a146c025090d02ee00280ba851700142ad4289804a0a32142c00507990616012818484ff001422f427d800a0e9213dc00514fd09b6002880481ff001407f426b804a4c4a12ac0051bf9094e01287ae84a30094a25424f804a377a125c0250ac508860028720842f00146e64211800a0a8a106c0050e9107ce002882283e3001440b41e7800a079a0f5c0252bb90776012870683b700941f741d9800a370a0e8c0051299030601280c0839f001491a41bf804a581a0dec02523b106e6002893c836b009486541af804a24120d6c0252d4d06ae01288e8834f009447341a5804a1a920cfc02511c5067601288d883270014ab8418d800a55ca0c4c005283105f6002949482ef00944494171804a22420b7c00504a1058e00281ac82c300144a1415f800a24c2014c02500510566002896e82a3001449a414d800a24ea0a5c00512ed051e0028946828300144ba413f800a25f209ec005125904de002892e826300144a0412d800a24ca095c0051289049e002894e82430014495411f800a24da08dc00512fd)))) (q (q (ReplayFast.packedGroup 6 0x187c0a882c104be06248de4073826a01cc11a40ad82c204c40f988fe803b276400e804313d202b4075815f261a265a056c0eb02be007402180ad02ee0cec97483e10f8503ae0ae801d07e6007402189e9039e03ac0b885a102e503ae0db815f01d616842d841cf836e00749e0848b01d6057c0d0825c82e7057c0b881a113ce05cc8018555158906de00e80431ac2268c00e415d935e03ac0af801d008606840ae8247266609fc801415d82be007402181b710e21f0441b815d123a02740f481cf14dd07a69e1801c839f057c98685a12ba6298a0dbc2ed003a0284178405f8d32139a00ec15f00e2007400481b6803b278c0d1805f13b2279c0db80eb13c6122c38c82a50dba187c00e89ae836f278c530805f81d6278c94e88190f8a2764438916f13c603ac4ec9297253a20643e2805f10e20bb46b080cb2b3606da065d2150062585a02fc9e301d64a7440c87c513b2017c438406b80d6032a08bc09d0c5103763c7821881b700f403240bd80ca00f4957405bacea258201ac035255d015e2ac81e8808712bc02b81150086191c257800d267e55b439184d902fe015c31c921926820b9a02bc8c9008712bcb5c872303ae025c2528e7706ba120426c80bd02fe1722001c53f0006197201ec38b00824fb401e82590fa21e14b0481d72345010601a8edd006a075c425403d806a075c079803d076209e410683d5108500f6026803503ae0e2c7ef93ed0f921cbc01e804128c2517c214902f00b642cc69790a6807b0e2c0eb80351fbe4fb43e88785218e42744248f1a806b0e2c0eb80350086045c2a7822d27d200c48f6827900ae09643e4879b007a0964018954f01b6099c0a784250f0e3bec06e8f1281b7036c2128114807b00f4786906320a203647624117a43e00d2021c0350086153c14893e70a52312c11680710062095444080832d66218a02bd54f252a096201ac22d0086075c3bb8117039e312c01a80fd039a015c21982bf0c36099413b9281291a093a132c0fd057e0734116804301e309940384057822e073c0218c4b006a015c07e945f055a326c07881d700e2189c43194d681e3010c62581cf0441015e07e838d044100d60219263006a01543474035845a00d41859219259e13b408b81d700ae5a84a6b4057841a045201ac04328be015c62581cf022e1ddc02a82e9006a01d407893be851b11b4111421f843e2202145c23700e10a26265806283d3052413a400f801e07a20d5c00f0355039e00780e683c7003c0f140d3801e034a067c00f019d0a0e0078a1e800b003c0024061801e018213fc00f08f909f6007829284eb003c4e040bb801e02ea139c00f0515046600781188387003c0e14271801e11da137c00f04fd09b6007852684ab003c12a4221801e0882129c00f06310936007894a8497003c5974247801e2d1a0e3c00f038d08e600782388457003ca974229801e1eca112c00f17e9088e00787ac83f7003c1a241f7801e57e20f2c00f2be506b6007954882fb003c0be417b801e1caa0b0c00f02c105de0078a6c82e3003c5a6416f801e2e6a09fc00f147d03ee007813e81eb003c54440eb801e279206fc00f16d902c600789a6815b003c5ad40a7801e284204bc00f0161024e0078a40811f003c5d740878d72013a038c00f02dd018e00780ac80bf00248b7405982ee165ca21404b801e01c450a4037801e03ea01ac17105c5007e14181f680330f9c144400f80c6006407e85fb05da17d4007801f07f20ff4025824d1a7e017c01a8ab515ca2b6457785bd0e2203d201ac04b0032018c00785f5003e0ff42fd83f90452199c07e8279012601642e8864122e60e4c04780eb06ca00dc41a803480bf012c09e401f8096003c00f85eb07ea17d42fd80191a7e093403181f30e4a03f4176805900be1a244e289b50c9a194c32a8711144a536ca218357139e2bc429a87bb0b7a05ec56a405f801e190400c401f80c6006411485fb05da01642fa801f00970064031822900bd007e00f8246801f006403185f5049a0c340258729010e198c940892326de0dec007855f0bd61d4a043c04b00c60154049805f07fa0ac202fc063003203f42fd80590bea025a025c06300aa006407e80930bf601642fa804b012e56e2025c063061a015400c80fd012617ec02c85f50096025c824404b803217d4940837b001e018c12689230552198c07e85fb29b6011c0d682250049006612680590bea3cec00c8063061e1c9404985fb060a42ac02a84252306029c1fc84d70096017c201401980c60c1418786590e4a006426185fb215618e402a808707520ff42f5837b236a037c25b842b053e18f4a12828c81bf0164b7140a7810e024c2fd80590bea025c651401980c60c14802830f0e4a17ec85580870bea08d4337822b0032029c1fa838b00c60c3c2fd866700aa021c1d483890a5a10bc2fd80590bea025c2b08856814f018c18787250bf60c14855863900aa021c02c85f5012e007c053408780c617d402c85eb0bfa3cec0438529045a037c18385d3037e0eda06fc0630bea01642f580870b76002433385fb0a9e2b7400f8c45005614a442b85d11ac20a5c2968dd8810f01642fa85fb010e4abc00f80de810f021c03140df80c6012c182409380b217d491c409180de3aca031c063049a17ac2fe84bd255e0fd41d183a700d201642fa94d710ae) (q (ReplayFast.packedGroup 6 0xa9447585b30b424ee440687ff071601ac04c809b24720eac8bd92f101ba4172035c5a11e95017e2a8859d0bb5003e0888001054a003c50a806b01f607cc24c91f90b42203c3ef805e814b03f400e406b822228540078001054a029c9dc880f0fbe12642d0805f87b20eac91c400f80e201ac02f811103f6003c06281171339003e007812680d70444000806b03e603e48cf81590d3203ec273833302760072035c1a3142a029c8cf89fb0d32139c09d8d6080bf029c088805f2772204c3ac80c7106e04bc05289b5000201c403681fb2612026c1c582a507aa176c01b855102060f9c6a090fe80bf017c07c812700e204448cf81590d3203ec2d092a5066601ac00e405f80be003e07c80fb028a04449a1800f03a1017e08881fb00bd046e004802680f31c342d0849f00f104460008a0e814703f40138001054a47ac0c79425229a08d40ee809d843a01c2036c00100c501ae0138001054a190403580551d6901ae0138001054a19040ea80351d69009e0538001136a284c2aa8027141e005c504806b1049009e0008a0f0002284c0d680a7136a15540f9801700d647e4959931b004e271a035c49b093226742728a14804f005c0138001142606b405389b50aaa07cc025806b2a3e0dc417c830d0dbe23c41d5899d0936045c04e947502ea3c5c371846b2aa501ae02580a70b36167c44e80170002284c0d689b50aaa07cc0c58a0b277256dc09886730c9e204440985b50aca172c3f987590936045c442809d00d605e4051806d03360a8a081c2a50dbe0e8c71540c9891e1a5c094828108d24a3c0ab40a98192104a048c21b00e1017e0d18204804f029c00092af18f6094c69a89b5004e046c0488b92804f00045078001035a07cc9578c7b04a634d426995b710221b9c426867928e2017c75940018002009c503805f936a01bc08f40018002029c0138043136a017c2a685570282288c088870d0b42473c5c593c31502027480393230476127c3ab875b16162d9c3ef882f1076086c1ec85dd07561b8c66a88390d7d017e01380a70002010c02f81411446019c9e18a8080bf029c021805f0152019c50a40a980be000401380a7008626d407c870d0b42127cae98833105e5b5c0ac80a9255e04ac0d581992b2102a602180f9093e029c2d0870d004e26d4ae98833105e5b5c0ac883b0f723fcc11c8ebb298e025c251807101de1874362840d1f95017e000805f2786049a02fc001004e029c02189b500be3fcc11c93c300862a342d095d3298e20ec04b875b07ce3ab4063405f804e4abc0008027014e010c038809727862a342d088411d7a0f9c02f40019426009c957800080cf16840dd4001804e34d412980a71d66281c22b80011415017e0cc822f2b22403404b402787e6029c0218a150086019c02f80a9136a168492a883b0206052c01380ee8207019c506804300ce017c05489b5075a2822054cbb102062e945ce870d0c61017e1f993c300ce010c0548137013a03ec07c814b00be03ba09bc0f5151a2a0c02f8a848153010c9e18137024e03d45468a8301fe02a209bd3c3008603fc00b80a7142a06a450440df8ada06bc0fc930480cf04dc09e80f50086023c07d84a307e605bc033875723ae243c06f86e122da50f209ec13701fe010c00b8a15133a027405483f3141104de25393c11426010ca8382b9041e28544da804303ae012c00e862124160c3c01e80db008604dc863854d241a11ec7df4137803a482c1878621218e4a6486141338c66064202fc05f1a3104c60f389b50302284a096cc1d00e1015e333805682570d9c7004085810a0342090c2bd22720072080c10d003903de099801c805b0aec016801c81d737240d340d185820072056ca7d058a007203cc3e11076217c96a405f804e20ea029ca43008628ea00bc017028e014c098800900f1014e0218147002f017c07b80170242014c08f4079823e01e40ec898e80f3017c07b80170242124424b81310086051a02fc16100f2051c02f8137002e048408f833b0b424bea02fc05f028e01e60218131054a005c09082690952047cb09801d031a4a2202fc05f233e054202fc05f01a2005c090849f02c2168419a958b10ba20dc0b095d30279017e0b0805f0262168400b812107e605342db811f01fe0cec96b405f802e048498c811e802f0584080812b015a07cc0758079028e005c00e811f067204c48cf805f02a104ae0758079028e02b40f9813102c2245c09b410181d6040403c8146820305842d080ad026203dc2478697015a04c400b801d023e07cc19c92ec81d703ac0b080ad02621c6400b801d025604040a386210b42126409680f70d2e222c4ab870b029a05b442f88150f724c7426692a7075606e420683712a22112c37e8256825b02b40988101028e12640b085a1002e0074095862101d60e2c1529507095644bc94c920d2256405c2aa942e820304ac0b081010aaa04f2080c8dd006212d405682a5155103ae03180ad815a010c0a38017003a058408f93c30256168436040ad8086051c0b085a1002e4f0c0c6801d023e0ce43718100802f005c0848146802f03ac098849902c2168408f80ad002e203c417870302a2043432082c104be04b44c782f5027903ae02181472786005e0b085a10e1a0434a8780ad238e05842d0811f026207cc056849909ce206400b832f0f8a) (ReplayFast.packedGroup 6 0x288c4cf833b184900ee13c83b104be01240388069000200cc01881c104f234d400490390cb202842f882a500ce00ec0ff804b1871019e60e80671d45013e004800100d20704025803900ca537419d81d524d100ee53c8038806700cc0278049003a0664038806903820c1416895cb053612740448069038200ea019c081009e0aac038830d293253ac15482ab2ad610cc12d8a73233e4e1c0198423030e478cb1a4081809e01be13c830300dd013e03881c10102013c006808701130f5c7094087803a000403481c10d1e030c03280491d360a7406a408180ee1a3c014965e80fb039411a403b8076080c11f404f80d2007425c806504b20a6c027839d03823a6c60a407784f219040374075844a008c0e34073808600da034c069009101be014873880d301a413c83b1255d01a600e806900e60a3c0374073a55e075c039820d228501ce00e92af03ae01a47f98055017a080414a891a80df4abc02a80da80db097c2598187064101ae152823500e604e403881cb0176015a033d42505ba0084135406180120ad2024c04900c2018a024c06b00ce00040048167291e01844df8275138a4c644c99465026a4dac0d781e704e20594512804905da01c430f8d2d2b3501ae033800100c226fc0b2898f05da009c431916f13260cec196806b1389019e03089bf0002059498840618002010c4e2801704ea0184986948f00e2264c486959a80c3005c0d089c504ea09c40b2850880a3209c00e403b9ec23da40fa8e4080670e440384023874201c4033803100a200240908033006e1b7c00280bf00c2045401186b5084e058c01d84b680c301440658865006600dc36f8067006204849358279008a002400090390cce018432c85f1011209f405c81af0bfe17dc213958d0be629e486690e321de0ebc793406180020f1c0a9891529b900ce06588650062048411690390196075c2b68727030a165c1f980a10012000403081530066450a030c72700660452028c3a7006240e406580670ace15b402881d701da037c14284dc80a3002400090390196075c1c58051003a4d4c60e8235004209bc10d916d22f60674a818cc107e617c48ae8187090a122c68f83dd12ca4c44126836a80a340e406581d707160ab460e8235072209bc91e916d2a0617fc13183f304f200240008667085a122c02883c702a64c42028c06503de0184ae7805080cf00c42b681d700ce02b40428071045a072c0659039074201b403a8727030a01bc2cb4075a07200dc36f806f80ee150a036d699250258d408e822680cf00c404283a100ce08b403a843280cf00c4056405f8b42288a010c02100e101764fc89f32632266202bc1f7045a077c1244053867649a201dc5c507d500b6116823d1c8d00a600b802900be00ec1c58d3500960174016814900a60004021807d00ae009c0364057808609c486140538002012c016814900860bb400b81a104e2400a01dc03b005200041c584cb0232005c029813f0342019c2d089a9004e400a01dc38b255e00a469a805700763afc037806503323af4038830d010e000400b81a10e2e015c1c592af00ca066475e804301262714a348a5d041228ac48e845703a602fc2e683cf146a087c0108eab26de0f0a037c06f005100ee014803b00df005c0218001004e103c114806da61a172a01dc05700be09e41c592af1a6a01940cc80fd056e0aac75e8e591c8239ec28b803b01b2500202fc05f07164abc8b7830f00c9017e8b7801d0052010c016804b0292270c000801700fa0684310805e80d714044d9405f82d615c2025c06f002d00b6073827480530e2c0314027804e000c1768863284a00a417486ed236e018a014c0031a6a4abca38884125c6009c00080c3003a0bb443194250212000c331918f26de4a042978e1d06960df4a56969b054a05ec3a98028804f0004061810080070004061801d021a009c176856510c650941a5817b00e2000c17486fd11ae095410f80ad0c924572001c071021a50940eb8243047a078c0f0802905be0b0401680030a5200d48d981be80530784a8082e704c230740e58029033e02540e6860f2885009e086834b04e6218a007d1bd0003005c4da8111004e068c08d8001001e01b450a84df102620dc407882f23ae01ac3f4879703f60a9450680a7009623bc98d805f2566012406489c70a9a187c4ce868f29320154acd8d6101fa04b4ac3406d80d6044400b81a3023607ec0138001136a1fa4268880f1026475c41b8037142a2834053804b00be4acc02495d30a9a187c50380c90d1e547c4ce80a3060901ae08880170236009c4da806b142a12640d184df0c8207ec053804b11d64c6c95986e3138e1534987919f104e52644c88303083e541c086809e80d7046c0888017034607ec4da806b09be1264053804b11d64c6c37189c7261e467c6b0406b82362852007c11b001e2834036808f022207ec000806b2a8e003c38a84cf101a1ffc07a92e107560a9425b808080db2854088800100d6003c38a82a5096e1684890406b822207ec000800f00d607c42668813106e203c417880d0ffe03e40778697014e009c15285a10bba56bc35f80710b6e153430f814b24720eac8bd92f125be4c0c0ac8123183a566c89982c71a5901ae50a800f02221fa40078a0d136a029c08893b9102620dc02f81a303f64c6c036800f0002))) (q (ReplayFast.packedGroup 6 0x1cdc34380208033006400280cd002e0344023830d044a01fc16a81d7279e009404e8234802f001400e802d002e466c015822d000e033408986870cce00041c584350042122c593875f0a2a0d7ca2087cd0ff24c44231402d800a033400e8687002e23f4010c0050ada096cab580bf014206d405c401d8e6e005e00b8019800a033406880690ada159c33f81d70866007c0479503036a17e40604017861a001406680d105a601fc052808b009203fc0eb8dad00020cfc176854d071610d4245801d02c6092c3df87c30f16015400b8991095200fa00bc76d042a006400b8dbd024a035c0ad80c501690076112900f07424a0200cd2510429001600c801d000a075c00591ed0d1d007600c822d000a075c00e8169006a002c1d4868f02fa16ac1b980ea803b007400281d70012002c01780212345006600c81d7001600f4017801c804301bca7b401d83ae002c02880048033075c0058049025a391a002c0050006075c005803d003200dc02485ab0c1100660eb801d003200141f99363001600f402480b30c1100760eb8040800b075c00c801103ae0064005801d2346008400280730089008601a83a90092002c0f69155075218240d98c330b5600dc33180e0803b075c00c800b0042075c00c800b0092000414580111d3600b4195804d00ce0cdc19c803b0a161604109916b105a168c2aa89a88033006400e4045808a01c200fc01f003900b601680708183037c038406b80d6007202bc05700e101b6036801c801b003407940bf84f2556205cc27902a902ce13c80b2816f17c403840b18c3a01c2055c5850039029e2a2801c814701c413c83dc814307e4038409f83aa007204dd6e10039026609c801c812b1d44038409381e20072041c07101060072047d63b0039023613c926a811753a400e4089aa1e0072043d31f00e10206457801c80ff098400e407d839a007203dc24100e101e605b807080ef041c00e406986060072033c00d1fb901860e5801c80b7043c00e4059801a3f4202ac00d041501360068fde807700347e24027801a081a00dc00d1fdd0066005800100e2012400c8035007a009c2e5801b047a086c81d832d1c09006e01a827a8033002c00c810d004e0134032814504f20964aa78cac8033002c0388049005a000400c85cb10c60c0402a80e28033006c0e581cd001601c4024802d00ca016415680192ab607f4b5e4019875249cc8d7801900750166005801b039607340388049005a00048d180592606016c9af40598752002c0388049005a09141219273235e15240608991008604cc0b180590b5603a401d405b84b2053c00b89a90162586c4d0401b8016006c0384055865a577c9368a028083003400580710082006e00d827a805f000417d8048804300f4008c0c30001002e02a801100c6019c9e1800b00ce00240008021006601bc01c40218022019c004800b04f201ec4cf8a23050601e400b401180aa00441d4802f00b6018401b837507da008468f4061821604149399683033e076c01b405b8022016c030822d0a760654b2a807080c3003401780370b563bb202dc02f07520044005827905da478cb41800100c205a49db848b02fa263c2d58b8315b900be008800b04f219da008c00105da016c1d483610022001400582790a760024024802f0115016e00080110016019c004804900de572a022c00104f20ce419b8b070456064c485873d0aaa1874a348a9c805f0ce419b822b0326211c54e4011801609e4008812d23da47bc02283a924e613ac8aa823100d2016c0b18bc8802304b41d494c1046e49cc6a481ed0a920b1c116800b04f20044245838b05da00044c7853b001200bc9f385290b76004c0d2842529fe11ec3da402f80120a1ca79938d007208540178a33164e0e3c0d887c91e5a4de482b406f86720cdc4d54011825a0ea48aa82d703da08c42a482c7045a002c13c8069002247b45704011801609e40378163032e10d49f385290b7600440098297034a050a037c0090002002c13c94fb07e64dfc29485bb107e242c56e40698a7604b2033c7370015013e0068fed07aa3b7a005c00b009100fe006808d1dd9002e02a800a803f503c160400b803a03f400580d3009d002e005801c801b0034057801e801b007400f8199001a070403b8120803f00fc00f800d0382019c018913880cf01bc024403f803a01dc0e0801f001a048200fc01f003a012400681c1046a034c03e80710012086c01f8067019a0e1201fc03f0382019c0668dad039226443c187cf00d101f600e81c1046a034c0068067019a0b04086801d038208d40698067019a00fc6d681c90f061f3c034800d058201c4186821d0436264446d810f04a101a603481c10072578c9b6888c803f01240068069038201bc066801f042e07d40968d8680df07040388c1d00cf01a40e0804fab0e0f54456403ba4e607aa019c04b0091007e006829d003d006e0168048802b070c1ab400d80920054038801b001a070460e4015803600cc006801d0062070400a807d00d2070405582150542223200ac0690382071414e8014803700ec027830d04f20ec401d804f00660aa40388067048a14fcb268ff100361d02033c0330076013c01882a900e2503c30e8096809f01bc01dc279076200ec0248071000200cc01881c104f234d403f80090196177cacd804f13de) (q (ReplayFast.packedGroup 5 0x2c1198003000200d403280330506012469a8a210aaa556a000c007006a00140058065006608cc00180091446000400691a300660cec197899f134627f2006c003000e00d4002800b00ca00cc0008a1d03e6002451182830e1a08443e1881511fd002e001800b1e6e000c005800d14460024a38400d800e01840058049045a00d40028003000251c44f7865900da27f405b832f0102038c03c8056801700bc0058089009200a40038061006a012c01c8009045a001400189910132014405d80568017001c01a8049009600e40148009045a0014001800105ea002c03582890bb228f2003c00300920014003802f017a012c14180af009a018c021805e800f01240018005000e00a496d82831a6a0124a5b8066800f00240028003000200345118007001e016419d93c3133d003e0038003001a02ac4f74007800600340028a1d00060024511809f000d003600080090092000c9578005009602f401c800d01564f0c02994dc801b01240008005009602f417a8003255e00e404f800b8012264402e809100d9001e0009319133d00160018199001634d40028e03091a07dc3008057002614f40c796350e81001600680070332002c0018d3500120014a10867f038e04b411a80e500f6024417584c502fe38e4b5d40078332002c0018005284200c447e82d10866001c6ed4005800a00360018062800b001408081990016000c69a8009038e08d403d8091098a5aec04884a31322450a002c199001600c40018d3500d2001400f80078162025a002c1990259000e00183a70009000e0018005000e02340074007800a00c40018007004602b4042852304da01d48cd81e50026095465f818f019d000e00280070046004400a800300c2079403b8220800700540028031000e008c0eb800d0002012400188630b962594180809b2481005600280070046075c136812c802300140188007004602b404280a700fa018413682230106024c00f400f800e001401181d700220032003c005074e00140eb80071c06003c14f812d01ca027400a867f020250840858250802b003c4598006801f005400280cd001e044c0038e0303ae028c0274015801e001406681130cce001c70181d7071608d4048828d035e17fc4c880392b9e006a007c737000e016c00280770176003c70181d7046a027402d80f7037a060a007c00500020bb42a681d3015203fc02480152b7a009a003c005019a0e2c00b8019014a14ec0ca942528421a1c11680070042021a003c0a50a761a1c333919b0056004ca108049000e0334176854d03a60b1c04a8027164e1e3428a87c1001e59cc21b8bdc80330014066801911fa) (ReplayFast.packedGroup 0 0x7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36287 : (runProg 6 (evenMask 217) (s36287,get4 s36287 0) p36287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h38 h70 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7268,(R u1 Z3 1)⟩,⟨Z985,(R (R Z4998 u12 12) u76 76),Z985,Z985⟩,⟨(R u104 Z2076 104),Z5970,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2914 49),(R Z6684 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4028,Z7621,(R (R Z193 u76 76) u84 84)⟩,⟨Z1292,(R Z5138 u96 96),Z1292,Z1292⟩,⟨Z2342,(R Z6092 u70 70),Z2342,Z2342⟩,⟨Z3108,(R Z6818 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4560,(R Z7790 u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1412,(R Z5312 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2536 113),Z6246,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),(R Z6965 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4858 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,Z5703,Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z6490,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,Z7114,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7296 u94 94),(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R (R Z5019 u12 12) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2125,(R Z6012 u108 108),Z2125,Z2125⟩,⟨Z2978,(R Z6715 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z300,(R (R (R Z4080 u12 12) u76 76) u96 96),(R Z7655 u108 108),Z300⟩,⟨Z1308,Z5183,Z1308,Z1308⟩,⟨(R Z2371 u42 42),Z6135,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3153 127),(R Z6851 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4698,(R Z7844 u108 108),(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),Z5486,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),Z6288,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4913 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1850 104),(R Z5739 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u38 Z2767 38),(R Z6526 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3564,Z7150,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R Z7365 u108 108),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R (R Z5055 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R Z6038 u70 70),Z2212,Z2212⟩,⟨(R u106 Z3007 106),Z6745,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z349,Z4158,Z7684,Z349⟩,⟨Z1338,(R (R Z5224 u84 84) u96 96),Z1338,Z1338⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6168,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,Z6883,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4747 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5541 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6402,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,(R Z7015 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R (R Z4934 u12 12) u76 76) u84 84),Z864,Z864⟩,⟨(R Z1920 u102 102),Z5780,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,Z7186,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7488,(R u65 Z128 65)⟩,⟨Z1264,(R Z5104 u96 96),Z1264,Z1264⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6067 u70 70),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3062 127),(R Z6768 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R Z7721 u94 94),(R u65 Z434 65)⟩,⟨Z1387,(R (R Z5266 u84 84) u96 96),Z1387,Z1387⟩,⟨(R u49 Z2513 49),Z6210,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3234 63),(R Z6908 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4782 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1765,(R Z5607 u96 96),Z1765,Z1765⟩,⟨Z2671,(R Z6450 u94 94),Z2671,Z2671⟩,⟨Z3412,Z7050,Z3412,Z3412⟩⟩,⟨⟨Z960,(R (R Z4974 u12 12) u76 76),Z960,Z960⟩,⟨(R Z1999 u40 40),Z5868,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6654 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,Z7237,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R Z7278 u108 108),(R u1 Z9 1)⟩,⟨(R Z995 u24 24),(R (R (R Z5004 u12 12) u76 76) u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5984,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2935,Z6691,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4052 u12 12) u76 76),Z7628,(R u1 Z213 1)⟩,⟨Z1296,(R Z5145 u96 96),Z1296,Z1296⟩,⟨Z2347,(R Z6098 u70 70),Z2347,Z2347⟩,⟨(R Z3118 u108 108),Z6825,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z502,Z4576,Z7796,Z502⟩,⟨(R (R Z1443 u76 76) u96 96),Z5453,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2541,Z6258,Z2541,Z2541⟩,⟨Z3264,(R Z6969 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4879,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R Z6499 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z7119 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7338 u108 108),(R u65 Z34 65)⟩,⟨Z1064,(R (R Z5034 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u106 Z2172 106),Z6022,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2990 u42 42),(R Z6722 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4098 u12 12) u76 76),(R Z7662 u108 108),(R u15 Z309 15)⟩,⟨Z1317,Z5190,Z1317,Z1317⟩,⟨(R u106 Z2380 106),Z6147,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),(R Z6858 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4720,(R Z7848 u108 108),(R u15 Z622 15)⟩,⟨Z1499,Z5509,Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z6302,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3298 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4919 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5747 u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u86 Z2788 86),Z6570,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3577,(R Z7166 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7392,Z88⟩,⟨Z1181,(R Z5061 u84 84),Z1181,Z1181⟩,⟨(R Z2236 u108 108),(R Z6043 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3011 106),Z6751,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4178,(R Z7697 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R Z5231 u84 84),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,(R Z6889 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z679,(R Z4751 u84 84),Z679,Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5550,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6408 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,(R (R Z7028 u70 70) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4956 u12 12) u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5785,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u127 Z2849 127),(R Z6612 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,(R Z7216 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R Z7579 u94 94),Z141⟩,⟨Z1273,Z5110,Z1273,Z1273⟩,⟨Z2318,(R Z6072 u70 70),Z2318,Z2318⟩,⟨Z3085,Z6777,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R (R Z7726 u94 94) u108 108),(R u65 Z446 65)⟩,⟨Z1392,(R Z5273 u84 84),Z1392,Z1392⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6215 u108 108),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3247 63),(R Z6913 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4821,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1787 u33 33),(R Z5655 u96 96),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2684,Z6460,Z2684,Z2684⟩,⟨Z3420,Z7065,Z3420,Z3420⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4978 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2006 104),Z5930,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6663,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3688,(R Z7244 u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7285 u108 108),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5009 u12 12) u76 76) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2105 u33 33) u42 42),Z5994,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u113 Z2947 113),Z6703,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4064 u12 12) u76 76),(R Z7634 u94 94),(R u65 Z238 65)⟩,⟨Z1300,Z5153,Z1300,Z1300⟩,⟨Z2352,Z6103,Z2352,Z2352⟩,⟨(R Z3122 u108 108),(R Z6830 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z506 u76 76),Z4644,(R Z7809 u108 108),(R Z506 u76 76)⟩,⟨Z1447,(R Z5460 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z6272,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3268 63),(R Z6974 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4897,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1822 34),(R Z5714 u96 96),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2743 113),(R Z6512 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7126 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7342,(R u1 Z38 1)⟩,⟨(R u86 Z1109 86),(R (R Z5044 u12 12) u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6027,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z2997 106),(R Z6728 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4108 u12 12) u76 76),Z7666,(R u79 Z328 79)⟩,⟨Z1324,(R Z5210 u84 84),Z1324,Z1324⟩,⟨(R u106 Z2387 106),(R Z6152 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3177,(R Z6874 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4737 u12 12) u76 76),Z7852,(R u79 Z645 79)⟩,⟨Z1506,Z5529,Z1506,Z1506⟩,⟨(R u49 Z2597 49),(R Z6308 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z7006 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1880 38),(R Z5752 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2806,(R Z6584 u108 108),Z2806,Z2806⟩,⟨Z3591,Z7172,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R Z7423 u94 94),(R u1 Z104 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5068 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2241,(R Z6052 u70 70),Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6756,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4202 u84 84),(R Z7703 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1369,(R (R Z5247 u84 84) u96 96),Z1369,Z1369⟩,⟨(R Z2478 u40 40),(R Z6190 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3217,(R Z6895 u70 70),Z3217,Z3217⟩⟩,⟨⟨Z689,Z4766,Z689,Z689⟩,⟨(R Z1628 u24 24),Z5573,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2660,Z6428,Z2660,Z2660⟩,⟨Z3375,(R Z7034 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4964 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5824,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2859,Z6619,Z2859,Z2859⟩,⟨Z3641,(R Z7227 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3978,(R Z7586 u94 94),(R Z162 u12 12)⟩,⟨Z1283,Z5115,Z1283,Z1283⟩,⟨Z2328,(R (R Z6082 u70 70) u108 108),Z2328,Z2328⟩,⟨Z3091,Z6791,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R Z7730 u94 94),(R u65 Z452 65)⟩,⟨Z1396,(R Z5288 u84 84),Z1396,Z1396⟩,⟨(R u113 Z2528 113),Z6223,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z6920 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4847,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,(R Z5662 u96 96),Z1796,Z1796⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,⟨Z3460,Z7095,Z3460,Z3460⟩⟩,⟨⟨Z969,(R (R Z4986 u12 12) u76 76),Z969,Z969⟩,⟨Z2029,(R Z5956 u70 70),Z2029,Z2029⟩,⟨(R u104 Z2899 104),Z6672,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3706,Z7257,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7289,(R u65 Z24 65)⟩,⟨Z1049,(R (R Z5015 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u106 Z2112 106),Z6000,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4074 u12 12) u76 76),(R Z7639 u94 94),(R u38 Z251 38)⟩,⟨Z1304,Z5168,Z1304,Z1304⟩,⟨(R u38 Z2362 38),Z6118,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3128 63),(R Z6835 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4685,Z7815,(R u79 Z551 79)⟩,⟨Z1490,Z5469,Z1490,Z1490⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6278,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3272 63),(R Z6979 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,(R (R Z4908 u12 12) u76 76),Z758,Z758⟩,⟨(R u34 Z1832 34),(R Z5728 u96 96),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2753,(R Z6519 u94 94),Z2753,Z2753⟩,⟨Z3543,Z7143,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3830,(R Z7349 u94 94),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1153 u24 24),(R (R Z5051 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R Z6032 u70 70),Z2191,Z2191⟩,⟨(R u106 Z3003 106),Z6732,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4122 u84 84),(R Z7680 u108 108),(R u79 Z341 79)⟩,⟨Z1334,(R Z5218 u84 84),Z1334,Z1334⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3195,Z6878,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4741 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5536 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2621 113),Z6342,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R (R Z7011 u70 70) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,Z5774,Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,Z7182,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7458,(R u65 Z117 65)⟩,⟨Z1257,(R Z5072 u84 84),Z1257,Z1257⟩,⟨Z2259,(R (R Z6058 u70 70) u94 94),Z2259,Z2259⟩,⟨(R u127 Z3051 127),Z6761,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4234 u84 84),(R Z7709 u94 94),(R u1 Z414 1)⟩,⟨Z1376,(R (R Z5258 u84 84) u96 96),Z1376,Z1376⟩,⟨(R Z2503 u108 108),Z6199,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3226 u94 94),(R Z6901 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,(R Z4776 u84 84),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5583,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,Z6442,Z2667,Z2667⟩,⟨Z3395,Z7041,Z3395,Z3395⟩⟩,⟨⟨Z934,(R (R (R Z4968 u12 12) u76 76) u96 96),Z934,Z934⟩,⟨(R (R u38 Z1948 38) u40 40),Z5855,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2881 u24 24),Z6624,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3649,(R Z7233 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z174,Z4002,Z7606,Z174⟩,⟨Z1288,Z5134,Z1288,Z1288⟩,⟨Z2338,(R Z6087 u70 70),Z2338,Z2338⟩,⟨Z3096,(R Z6813 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4502,Z7775,(R (R Z481 u12 12) u42 42)⟩,⟨Z1403,(R Z5306 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2532 113),Z6232,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),(R Z6944 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4854 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,Z5686,Z1800,Z1800⟩,⟨(R Z2698 u84 84),Z6482,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3467,Z7105,Z3467,Z3467⟩⟩,⟨⟨Z978,(R (R Z4990 u12 12) u76 76),Z978,Z978⟩,⟨(R u104 Z2064 104),Z5963,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2903 88),(R Z6678 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3729,Z7262,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7269,(R u1 Z5 1)⟩,⟨Z986,(R (R Z5000 u12 12) u76 76),Z986,Z986⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5978,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6686 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z4038,(R Z7624 u108 108),Z194⟩,⟨Z1293,(R Z5140 u96 96),Z1293,Z1293⟩,⟨Z2343,(R Z6094 u70 70),Z2343,Z2343⟩,⟨Z3110,Z6820,Z3110,Z3110⟩⟩,⟨⟨Z491,Z4568,Z7793,Z491⟩,⟨Z1424,(R Z5420 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2537 113),Z6248,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),(R (R Z6966 u70 70) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4863,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z5704,Z1813,Z1813⟩,⟨(R u49 Z2719 49),Z6491,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,Z7115,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7321 u94 94),(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),(R (R Z5020 u12 12) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z6014,Z2135,Z2135⟩,⟨(R Z2986 u42 42),(R Z6718 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4081 u12 12) u76 76),Z7656,(R u15 Z302 15)⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨(R u106 Z2375 106),Z6136,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3154 127),Z6853,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4708,(R Z7845 u108 108),Z618⟩,⟨(R Z1495 u94 94),Z5487,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2571 113),Z6290,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3293 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4915 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1851 104),(R Z5741 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2775 u22 22),(R Z6527 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,Z7151,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,Z7368,(R u65 Z64 65)⟩,⟨(R u88 Z1161 88),(R (R Z5056 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R Z6039 u70 70),Z2229,Z2229⟩,⟨(R u106 Z3008 106),Z6746,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,Z4172,Z7685,Z353⟩,⟨(R Z1339 u94 94),(R Z5225 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6170,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,(R Z6884 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z669,(R (R Z4748 u12 12) u76 76),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5545,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6404,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z7025 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z4935 u12 12) u76 76) u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1922 u102 102),Z5782,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6608,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3618,Z7187,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R Z7567 u94 94),(R u65 Z129 65)⟩,⟨Z1265,Z5105,Z1265,Z1265⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6068 u70 70),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3063 127),(R Z6774 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R (R Z7723 u94 94) u108 108),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5267 u84 84) u96 96),Z1388,Z1388⟩,⟨(R u49 Z2514 49),Z6211,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),(R Z6909 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4783 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1770,Z5613,Z1770,Z1770⟩,⟨Z2678,(R Z6451 u94 94),Z2678,Z2678⟩,⟨Z3413,Z7051,Z3413,Z3413⟩⟩,⟨⟨Z961,(R (R Z4975 u12 12) u76 76),Z961,Z961⟩,⟨(R Z2001 u40 40),Z5869,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,(R Z6655 u108 108),Z2886,Z2886⟩,⟨Z3682,(R Z7239 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7281,(R u1 Z12 1)⟩,⟨(R Z996 u24 24),(R (R (R Z5006 u12 12) u76 76) u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5986 u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6695,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4054 u12 12) u76 76) u84 84),Z7630,(R u65 Z232 65)⟩,⟨Z1297,(R Z5146 u96 96),Z1297,Z1297⟩,⟨Z2348,(R Z6099 u70 70),Z2348,Z2348⟩,⟨Z3119,Z6826,Z3119,Z3119⟩⟩,⟨⟨(R u106 Z503 106),Z4584,Z7806,(R u106 Z503 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5454 u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),Z6260,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),(R Z6970 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4890,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R Z5709 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R Z6500 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3510,(R Z7120 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7339,Z35⟩,⟨Z1075,(R (R Z5035 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u106 Z2181 106),Z6023,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2991 u42 42),(R Z6723 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4100 u12 12) u76 76),Z7663,(R u15 Z315 15)⟩,⟨Z1318,Z5191,Z1318,Z1318⟩,⟨(R u106 Z2381 106),Z6148,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),Z6860,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4733 u12 12) u76 76),Z7849,(R u15 Z630 15)⟩,⟨Z1501,(R Z5521 u96 96),Z1501,Z1501⟩,⟨(R Z2593 u98 98),Z6303,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R Z3316 u96 96),(R (R Z6990 u70 70) u94 94),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4920 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z5749 u96 96),Z1871,Z1871⟩,⟨(R u86 Z2794 86),Z6572,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3578,Z7168,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,Z7395,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5062 u84 84) u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u108 108),(R Z6044 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3013,Z6752,Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4182,(R (R Z7700 u94 94) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R Z5232 u84 84),Z1356,Z1356⟩,⟨Z2454,Z6186,Z2454,Z2454⟩,⟨Z3211,(R (R Z6890 u70 70) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z682,Z4754,Z682,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5560,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩,⟨Z3359,(R (R Z7029 u70 70) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u86 Z907 86),(R (R Z4958 u12 12) u76 76),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5787,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u127 Z2850 127),Z6615,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,Z7219,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z147,Z3885,(R Z7580 u94 94),Z147⟩,⟨Z1274,Z5111,Z1274,Z1274⟩,⟨Z2319,(R Z6078 u70 70),Z2319,Z2319⟩,⟨Z3086,Z6778,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R Z4426 u96 96),(R Z7727 u94 94),(R u65 Z447 65)⟩,⟨Z1393,(R Z5274 u84 84),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6216 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z6914 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4823,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1788 u33 33),(R Z5659 u96 96),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2685,Z6462,Z2685,Z2685⟩,⟨Z3452,Z7066,Z3452,Z3452⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4979 u12 12) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2007 104),(R Z5934 u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6667,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3697,(R Z7245 u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7286 u108 108),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5010 u12 12) u76 76) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2107 u33 33) u42 42),Z5995,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u113 Z2952 113),Z6704,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4066 u12 12) u76 76),(R Z7635 u94 94),(R u65 Z239 65)⟩,⟨Z1301,Z5154,Z1301,Z1301⟩,⟨(R u38 Z2356 38),Z6104,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3123 u108 108),(R Z6831 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z512,Z4676,(R Z7810 u108 108),Z512⟩,⟨Z1452,(R Z5462 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z6274 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),(R Z6976 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,(R Z5715 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2744 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R Z7127 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3827,(R Z7345 u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5045 u12 12) u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6028,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z2998,(R Z6729 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4112 u12 12) u76 76),Z7676,(R u79 Z331 79)⟩,⟨Z1328,(R (R Z5211 u84 84) u96 96),Z1328,Z1328⟩,⟨Z2390,Z6155,Z2390,Z2390⟩,⟨Z3182,(R Z6875 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4738 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,Z5531,Z1507,Z1507⟩,⟨(R u49 Z2598 49),Z6314,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3323,(R Z7007 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5763,Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z6587,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,Z7176,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z113,Z3866,Z7430,Z113⟩,⟨Z1235,(R Z5069 u84 84),Z1235,Z1235⟩,⟨Z2247,(R Z6054 u70 70),Z2247,Z2247⟩,⟨(R u127 Z3045 127),Z6758,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4206 u84 84),(R Z7706 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1370,(R Z5248 u84 84),Z1370,Z1370⟩,⟨(R Z2479 u40 40),(R Z6191 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3220,(R Z6898 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z690,Z4767,Z690,Z690⟩,⟨Z1629,Z5577,Z1629,Z1629⟩,⟨Z2664,(R Z6430 u108 108),Z2664,Z2664⟩,⟨Z3376,(R Z7036 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z917,(R (R Z4965 u12 12) u76 76),Z917,Z917⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5833,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2860,Z6620,Z2860,Z2860⟩,⟨Z3642,Z7229,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3982 u84 84),(R Z7587 u94 94),(R Z163 u12 12)⟩,⟨Z1285,Z5126,Z1285,Z1285⟩,⟨Z2329,(R (R Z6083 u70 70) u108 108),Z2329,Z2329⟩,⟨Z3092,Z6792,Z3092,Z3092⟩⟩,⟨⟨Z455,Z4496,(R Z7731 u94 94),Z455⟩,⟨Z1398,(R Z5290 u84 84),Z1398,Z1398⟩,⟨(R u113 Z2529 113),Z6228,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5671,Z1797,Z1797⟩,⟨(R Z2695 u84 84),(R Z6474 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3462,(R Z7096 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z972,(R (R Z4987 u12 12) u76 76),Z972,Z972⟩,⟨(R u104 Z2061 104),Z5958,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u88 Z2900 88),(R Z6674 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3719,Z7259,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7290,(R u65 Z25 65)⟩,⟨(R u86 Z1051 86),(R (R Z5016 u12 12) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2113 106),Z6007,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2958 113),Z6711,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4076 u12 12) u76 76),(R Z7640 u94 94),(R u38 Z260 38)⟩,⟨Z1305,Z5170,Z1305,Z1305⟩,⟨(R u38 Z2363 38),Z6120,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3140 63),(R Z6836 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4688,Z7817,(R u79 Z555 79)⟩,⟨Z1491,Z5470,Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z6280,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),(R Z6980 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4909 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1833 34),(R Z5729 u96 96),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u38 Z2756 38),(R Z6522 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3553,Z7144,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R Z7350 u94 94),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),(R (R Z5052 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,(R Z6034 u70 70),Z2193,Z2193⟩,⟨Z3004,Z6736,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R Z7681 u108 108),(R u79 Z343 79)⟩,⟨(R Z1335 u94 94),(R Z5221 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z6879,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4743 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5537 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6344,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,(R Z7012 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,Z5775,Z1913,Z1913⟩,⟨(R u63 Z2823 63),Z6596,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3614,(R Z7183 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R Z7480 u108 108),(R u65 Z118 65)⟩,⟨Z1259,Z5088,Z1259,Z1259⟩,⟨(R Z2263 u42 42),(R (R Z6059 u70 70) u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3056 127),Z6762,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4242 u84 84),(R Z7710 u94 94),(R u1 Z415 1)⟩,⟨Z1377,(R (R Z5260 u84 84) u96 96),Z1377,Z1377⟩,⟨(R u49 Z2509 49),Z6200,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),(R Z6904 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,(R Z4779 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5585,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z6444,Z2668,Z2668⟩,⟨Z3397,(R Z7042 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z935,(R (R Z4969 u12 12) u76 76),Z935,Z935⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6626,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3651,Z7234,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4006 u96 96),Z7609,(R (R Z188 u76 76) u84 84)⟩,⟨Z1289,Z5135,Z1289,Z1289⟩,⟨Z2339,(R Z6088 u70 70),Z2339,Z2339⟩,⟨Z3099,Z6815,Z3099,Z3099⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4522 u96 96),(R Z7787 u108 108),(R (R Z482 u12 12) u42 42)⟩,⟨Z1405,(R Z5307 u84 84),Z1405,Z1405⟩,⟨(R u113 Z2533 113),Z6234,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),(R Z6959 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4855 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1801,Z5694,Z1801,Z1801⟩,⟨(R Z2699 u84 84),Z6483,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3488,Z7106,Z3488,Z3488⟩⟩,⟨⟨Z979,(R (R (R Z4991 u12 12) u76 76) u96 96),Z979,Z979⟩,⟨(R u104 Z2065 104),Z5964,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6679 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3730,Z7263,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7270,(R u1 Z6 1)⟩,⟨Z990,(R (R Z5001 u12 12) u76 76),Z990,Z990⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5982,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6688 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4044,(R Z7625 u108 108),(R u1 Z200 1)⟩,⟨Z1294,(R Z5143 u96 96),Z1294,Z1294⟩,⟨Z2344,(R Z6095 u70 70),Z2344,Z2344⟩,⟨Z3112,Z6821,Z3112,Z3112⟩⟩,⟨⟨(R u106 Z492 106),Z4572,Z7794,(R u106 Z492 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5427,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6250 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),(R Z6967 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4864,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,Z5705,Z1814,Z1814⟩,⟨(R u113 Z2727 113),Z6492,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,Z7116,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7331,(R u65 Z31 65)⟩,⟨(R u86 Z1059 86),(R (R Z5030 u12 12) u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2168 106),Z6018,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2988 u42 42),(R Z6719 u70 70),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4084 u12 12) u76 76),Z7657,(R u15 Z305 15)⟩,⟨Z1311,Z5188,Z1311,Z1311⟩,⟨Z2377,Z6139,Z2377,Z2377⟩,⟨(R u127 Z3162 127),Z6854,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4710,(R Z7846 u108 108),(R u15 Z619 15)⟩,⟨(R Z1496 u94 94),Z5504,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6291,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4917 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,(R Z5745 u96 96),Z1854,Z1854⟩,⟨Z2781,(R Z6528 u94 94),Z2781,Z2781⟩,⟨Z3574,Z7161,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R Z7389 u108 108),(R u65 Z69 65)⟩,⟨(R u88 Z1162 88),(R Z5058 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,(R Z6040 u70 70),Z2230,Z2230⟩,⟨Z3009,Z6747,Z3009,Z3009⟩⟩,⟨⟨Z354,Z4174,Z7686,Z354⟩,⟨(R Z1340 u94 94),(R Z5227 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6172,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R Z6886 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z671,(R (R Z4749 u12 12) u76 76),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5547,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6405 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3353,(R Z7026 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4936 u12 12) u76 76) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1923,Z5783,Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z6610 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7190,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7576,(R u65 Z130 65)⟩,⟨Z1267,Z5107,Z1267,Z1267⟩,⟨Z2295,(R Z6070 u70 70),Z2295,Z2295⟩,⟨Z3068,Z6775,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4370,(R (R Z7724 u94 94) u108 108),(R u65 Z440 65)⟩,⟨Z1389,(R Z5269 u84 84),Z1389,Z1389⟩,⟨(R u49 Z2515 49),Z6212,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3240 63),(R Z6911 u70 70),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4815 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1783,Z5639,Z1783,Z1783⟩,⟨Z2679,(R Z6452 u94 94),Z2679,Z2679⟩,⟨Z3417,Z7052,Z3417,Z3417⟩⟩,⟨⟨Z962,(R (R Z4976 u12 12) u76 76),Z962,Z962⟩,⟨(R Z2002 u40 40),Z5871,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6656 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3684,(R Z7240 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3758,(R Z7283 u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨Z1023,(R (R (R Z5007 u12 12) u76 76) u96 96),Z1023,Z1023⟩,⟨Z2083,(R Z5987 u94 94),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6696,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4056 u12 12) u76 76) u84 84),Z7631,(R u65 Z233 65)⟩,⟨Z1298,(R Z5147 u96 96),Z1298,Z1298⟩,⟨(R u38 Z2350 38),(R Z6100 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3120 u108 108),Z6827,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4628,Z7807,(R u106 Z504 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5456 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2543 49),Z6264,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4892,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1820 34),(R Z5712 u96 96),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2738 113),(R Z6503 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3512,(R (R Z7123 u94 94) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,Z7340,(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5042 u12 12) u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6024,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z2992,(R (R Z6726 u70 70) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4104 u12 12) u76 76),Z7664,(R u15 Z318 15)⟩,⟨Z1322,Z5192,Z1322,Z1322⟩,⟨Z2384,(R Z6150 u108 108),Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6861,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4734 u12 12) u76 76) u84 84),Z7850,(R u15 Z632 15)⟩,⟨Z1503,Z5522,Z1503,Z1503⟩,⟨Z2594,Z6304,Z2594,Z2594⟩,⟨Z3317,(R (R Z6991 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4922 u12 12) u76 76) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1873 38),(R Z5750 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2797 86),Z6580,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3579,Z7170,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,Z7396,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5063 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u108 108),(R Z6050 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,(R Z6753 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4188,(R Z7701 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1363,(R Z5234 u84 84),Z1363,Z1363⟩,⟨(R Z2475 u40 40),Z6187,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3214,(R Z6892 u70 70),Z3214,Z3214⟩⟩,⟨⟨Z685,Z4756,Z685,Z685⟩,⟨Z1618,Z5563,Z1618,Z1618⟩,⟨Z2647,Z6416,Z2647,Z2647⟩,⟨Z3372,(R Z7031 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4960 u12 12) u76 76),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u38 Z1933 38),Z5788,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),Z6616,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,(R Z7222 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z153,Z3886,(R (R Z7583 u94 94) u108 108),Z153⟩,⟨Z1280,Z5112,Z1280,Z1280⟩,⟨Z2326,(R Z6079 u70 70),Z2326,Z2326⟩,⟨Z3087,Z6784,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),Z4458,(R Z7728 u94 94),(R u65 Z449 65)⟩,⟨Z1394,(R Z5275 u84 84),Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z6219,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z6915 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4825,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u33 33),(R Z5660 u96 96),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2687,Z6463,Z2687,Z2687⟩,⟨Z3456,Z7067,Z3456,Z3456⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4980 u12 12) u76 76) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2009 104),(R Z5954 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6668,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3699,(R Z7246 u94 94),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7287,(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5011 u12 12) u76 76) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2108 u33 33) u42 42),Z5996,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u113 Z2953 113),Z6706,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4068 u12 12) u76 76),(R Z7637 u94 94),(R Z244 u70 70)⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨(R u38 Z2357 38),Z6106,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3124,(R Z6833 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z525 15),Z4680,Z7812,(R u15 Z525 15)⟩,⟨Z1469,(R Z5463 u96 96),Z1469,Z1469⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6275 u108 108),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3270 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4906 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1827,(R Z5716 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2745 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7137,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7347 u94 94),(R u1 Z40 1)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R Z5046 u12 12) u76 76),(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6030 u70 70),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u106 Z3001 106),(R Z6730 u70 70),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4116 u12 12) u76 76),(R Z7678 u108 108),(R u79 Z335 79)⟩,⟨Z1329,(R Z5212 u84 84),Z1329,Z1329⟩,⟨(R u106 Z2393 106),Z6158,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3188,(R Z6876 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4739 u12 12) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R Z5532 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2608 49),(R Z6330 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,(R Z7008 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4926 u12 12) u76 76) u84 84) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1897 u33 33),Z5765,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2811 63),Z6590,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z7177 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R Z7441 u94 94),(R u65 Z115 65)⟩,⟨Z1236,(R Z5070 u84 84),Z1236,Z1236⟩,⟨Z2248,(R Z6055 u70 70),Z2248,Z2248⟩,⟨(R u127 Z3049 127),(R Z6759 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R (R Z4210 u84 84) u96 96),(R (R Z7707 u94 94) u108 108),Z406⟩,⟨Z1371,(R Z5254 u84 84),Z1371,Z1371⟩,⟨(R u104 Z2494 104),(R Z6192 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3224,(R Z6899 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z691,(R (R Z4773 u84 84) u96 96),Z691,Z691⟩,⟨(R Z1630 u24 24),Z5580,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,(R Z6432 u108 108),Z2665,Z2665⟩,⟨Z3392,Z7037,Z3392,Z3392⟩⟩,⟨⟨Z922,(R (R Z4966 u12 12) u76 76),Z922,Z922⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5834,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2870,Z6622,Z2870,Z2870⟩,⟨Z3644,Z7230,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,(R Z3984 u84 84),(R Z7600 u108 108),Z164⟩,⟨Z1286,(R Z5127 u96 96),Z1286,Z1286⟩,⟨Z2330,(R (R Z6084 u70 70) u108 108),Z2330,Z2330⟩,⟨Z3093,(R Z6807 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z459,Z4498,(R Z7732 u94 94),Z459⟩,⟨Z1399,(R Z5301 u84 84),Z1399,Z1399⟩,⟨(R u113 Z2530 113),Z6230,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),(R Z6929 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4849 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,Z5683,Z1798,Z1798⟩,⟨(R Z2696 u84 84),(R Z6476 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3464,(R Z7102 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z973,(R (R Z4988 u12 12) u76 76),Z973,Z973⟩,⟨(R u104 Z2062 104),Z5960,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6675 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3725,(R Z7260 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,Z7291,(R u65 Z26 65)⟩,⟨(R u86 Z1052 86),(R (R Z5017 u12 12) u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2115 106),Z6008,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2961,Z6712,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4077 u12 12) u76 76) u96 96),(R Z7641 u94 94),(R u38 Z262 38)⟩,⟨Z1306,Z5171,Z1306,Z1306⟩,⟨Z2364,Z6124,Z2364,Z2364⟩,⟨(R u127 Z3151 127),(R Z6837 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4692,(R Z7835 u108 108),(R u79 Z556 79)⟩,⟨Z1492,Z5472,Z1492,Z1492⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6282,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3274 63),(R Z6981 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4910 u12 12) u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1834 34),(R Z5730 u96 96),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2764,(R Z6523 u94 94),Z2764,Z2764⟩,⟨Z3560,Z7146,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3832,(R Z7351 u94 94),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u88 Z1156 88),(R (R Z5053 u12 12) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2198,(R Z6035 u70 70),Z2198,Z2198⟩,⟨(R u106 Z3005 106),(R Z6737 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4146 u96 96),Z7682,(R u79 Z344 79)⟩,⟨(R Z1336 u94 94),(R Z5222 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6164,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,Z6881,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4745 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5538 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z6347,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,(R Z7013 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z5777,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,Z7184,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R Z7481 u108 108),(R u65 Z126 65)⟩,⟨Z1260,Z5094,Z1260,Z1260⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6060 u70 70) u94 94),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3057 127),Z6763,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4246 u84 84),(R Z7711 u94 94),(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5264 u84 84) u96 96),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6202,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),(R Z6905 u70 70),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z704,(R Z4780 u84 84),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6446,Z2669,Z2669⟩,⟨Z3399,Z7045,Z3399,Z3399⟩⟩,⟨⟨Z940,(R (R Z4971 u12 12) u76 76),Z940,Z940⟩,⟨Z1990,Z5864,Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),Z6627,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3661,Z7235,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4012,Z7610,(R Z189 u76 76)⟩,⟨Z1290,Z5136,Z1290,Z1290⟩,⟨Z2340,(R Z6090 u70 70),Z2340,Z2340⟩,⟨Z3101,Z6816,Z3101,Z3101⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4538 u96 96),(R Z7788 u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨Z1407,(R Z5308 u84 84),Z1407,Z1407⟩,⟨(R u113 Z2534 113),Z6242,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4856 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5698,Z1808,Z1808⟩,⟨Z2700,Z6486,Z2700,Z2700⟩,⟨Z3489,(R Z7107 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z980,(R (R Z4992 u12 12) u76 76),Z980,Z980⟩,⟨(R u104 Z2073 104),Z5966,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6682 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3732,Z7266,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z7271,(R u1 Z8 1)⟩,⟨(R Z992 u24 24),(R (R (R Z5002 u12 12) u76 76) u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5983,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6690,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4050 u12 12) u76 76),(R Z7626 u108 108),(R u1 Z201 1)⟩,⟨Z1295,(R Z5144 u96 96),Z1295,Z1295⟩,⟨Z2345,(R Z6096 u70 70),Z2345,Z2345⟩,⟨Z3115,(R Z6824 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z495 106),Z4574,Z7795,(R u106 Z495 106)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5430,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6252 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3263 127),(R Z6968 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4877,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z5706,Z1815,Z1815⟩,⟨(R u113 Z2731 113),(R Z6498 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,Z7117,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R Z7332 u94 94),(R u65 Z32 65)⟩,⟨Z1063,(R (R Z5032 u12 12) u76 76),Z1063,Z1063⟩,⟨(R u106 Z2169 106),Z6019,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2989 u42 42),(R (R Z6720 u70 70) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4092 u12 12) u76 76),Z7658,(R u15 Z308 15)⟩,⟨Z1316,Z5189,Z1316,Z1316⟩,⟨Z2378,Z6140,Z2378,Z2378⟩,⟨(R u127 Z3163 127),Z6855,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4716,(R Z7847 u108 108),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),Z5505,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2574 113),Z6292,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3296 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4918 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1863 104),(R Z5746 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u86 Z2783 86),(R Z6532 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3575,(R Z7165 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3849,(R Z7390 u108 108),(R (R Z87 u70 70) u98 98)⟩,⟨(R u88 Z1165 88),(R Z5059 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2235,(R Z6042 u70 70),Z2235,Z2235⟩,⟨(R u106 Z3010 106),Z6748,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4176,Z7687,(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R Z5230 u84 84),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6182,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,(R Z6888 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z676,(R (R Z4750 u12 12) u76 76),Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5548,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6407 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3355,(R (R Z7027 u70 70) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z888,(R (R (R Z4955 u12 12) u76 76) u96 96),Z888,Z888⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5784,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u127 Z2847 127),(R Z6611 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,Z7215,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z7577,Z139⟩,⟨Z1268,Z5109,Z1268,Z1268⟩,⟨Z2317,(R Z6071 u70 70),Z2317,Z2317⟩,⟨Z3071,Z6776,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4410,(R (R Z7725 u94 94) u108 108),(R u65 Z441 65)⟩,⟨Z1390,(R Z5272 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6214 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R (R Z6912 u70 70) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4818,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1786 u33 33),(R Z5653 u96 96),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2681,Z6458,Z2681,Z2681⟩,⟨Z3418,(R Z7057 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z963,(R (R Z4977 u12 12) u76 76),Z963,Z963⟩,⟨(R u104 Z2004 104),Z5872,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z6662,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3686,(R (R Z7243 u94 94) u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7284 u108 108),(R u65 Z19 65)⟩,⟨Z1037,(R (R (R Z5008 u12 12) u76 76) u96 96),Z1037,Z1037⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z5988 u94 94),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u113 Z2946 113),Z6702,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4062 u12 12) u76 76),Z7632,(R u65 Z237 65)⟩,⟨Z1299,Z5152,Z1299,Z1299⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨(R Z3121 u108 108),Z6828,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4638,(R Z7808 u108 108),(R u106 Z505 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5458 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6270,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3267 63),(R Z6973 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4896,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1821 34),(R Z5713 u96 96),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2739 113),(R Z6504 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z7125 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7341,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5043 u12 12) u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6026,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u106 Z2994 106),(R Z6727 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4106 u12 12) u76 76),Z7665,(R u15 Z320 15)⟩,⟨Z1323,(R Z5208 u84 84),Z1323,Z1323⟩,⟨(R u106 Z2386 106),(R Z6151 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3175,Z6872,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4736 u12 12) u76 76),Z7851,(R u15 Z634 15)⟩,⟨Z1504,Z5528,Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R Z6307 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R Z7001 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z811,(R (R (R Z4923 u12 12) u76 76) u84 84),Z811,Z811⟩,⟨(R u38 Z1874 38),(R Z5751 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2800 u102 102),(R Z6583 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,Z7171,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R Z7412 u94 94),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5065 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2240 u108 108),(R Z6051 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3024 63),Z6755,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4198 u84 84),(R Z7702 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1364,(R Z5235 u84 84),Z1364,Z1364⟩,⟨Z2477,Z6188,Z2477,Z2477⟩,⟨Z3215,(R Z6893 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z688,(R Z4757 u96 96),Z688,Z688⟩,⟨(R Z1627 u24 24),Z5565,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2654,Z6420,Z2654,Z2654⟩,⟨Z3373,(R Z7032 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z909 86),(R (R Z4962 u12 12) u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u38 Z1934 38),Z5823,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,Z6618,Z2855,Z2855⟩,⟨Z3639,Z7226,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3976 u12 12) u76 76),(R Z7585 u94 94),Z160⟩,⟨Z1282,Z5114,Z1282,Z1282⟩,⟨Z2327,(R Z6080 u70 70),Z2327,Z2327⟩,⟨Z3088,Z6790,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z450 65),Z4482,(R Z7729 u94 94),(R u65 Z450 65)⟩,⟨Z1395,(R Z5276 u84 84),Z1395,Z1395⟩,⟨(R u113 Z2527 113),Z6222,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z6916 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4838 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1791 u33 33),(R Z5661 u96 96),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2690,Z6464,Z2690,Z2690⟩,⟨Z3458,Z7080,Z3458,Z3458⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4981 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5955 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),Z6670,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3703,(R Z7247 u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7288,(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R (R Z5013 u12 12) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2110 106),Z5998,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2955 113),Z6707,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,(R (R Z4072 u12 12) u76 76),(R (R Z7638 u94 94) u108 108),Z249⟩,⟨Z1303,Z5166,Z1303,Z1303⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4684,Z7813,(R u79 Z550 79)⟩,⟨Z1470,Z5465,Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R Z6276 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),(R Z6978 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4907 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,(R Z5726 u96 96),Z1828,Z1828⟩,⟨Z2750,(R (R Z6516 u94 94) u108 108),Z2750,Z2750⟩,⟨Z3542,Z7142,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R (R Z7348 u94 94) u108 108),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5047 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2189,(R Z6031 u70 70),Z2189,Z2189⟩,⟨Z3002,Z6731,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4120 u12 12) u76 76),(R Z7679 u108 108),(R u79 Z340 79)⟩,⟨Z1330,(R Z5214 u84 84),Z1330,Z1330⟩,⟨(R Z2398 u102 102),Z6161,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,(R Z6877 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4740 u12 12) u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,(R Z5534 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z6338,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z7010 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5767,Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z6591,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,Z7180,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R Z7443 u94 94),(R u65 Z116 65)⟩,⟨Z1248,(R Z5071 u84 84),Z1248,Z1248⟩,⟨Z2250,(R Z6056 u70 70),Z2250,Z2250⟩,⟨(R u127 Z3050 127),Z6760,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4230 u84 84),(R Z7708 u94 94),(R u1 Z408 1)⟩,⟨Z1375,(R Z5257 u84 84),Z1375,Z1375⟩,⟨(R u104 Z2495 104),Z6198,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3225 u94 94),(R Z6900 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,(R Z4774 u84 84),Z693,Z693⟩,⟨(R Z1631 u24 24),Z5581,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩,⟨Z3393,Z7040,Z3393,Z3393⟩⟩,⟨⟨Z923,(R (R Z4967 u12 12) u76 76),Z923,Z923⟩,⟨(R u38 Z1944 38),Z5853,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2880 u40 40),Z6623,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3992,Z7604,(R Z165 u12 12)⟩,⟨Z1287,Z5128,Z1287,Z1287⟩,⟨Z2331,(R Z6086 u70 70),Z2331,Z2331⟩,⟨Z3094,Z6809,Z3094,Z3094⟩⟩,⟨⟨Z465,Z4500,Z7774,Z465⟩,⟨Z1401,(R Z5303 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z6231,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),(R Z6934 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4851 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1799,Z5685,Z1799,Z1799⟩,⟨(R Z2697 u84 84),Z6479,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3465,Z7104,Z3465,Z3465⟩⟩,⟨⟨Z974,(R (R Z4989 u12 12) u76 76),Z974,Z974⟩,⟨(R u104 Z2063 104),Z5962,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 Z2902 104),(R Z6676 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3726,Z7261,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z7292,(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R (R Z5018 u12 12) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2116 106),(R Z6011 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2965,(R Z6714 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4078 u12 12) u76 76) u96 96),(R Z7642 u94 94),(R Z268 u22 22)⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨(R u38 Z2368 38),(R Z6128 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3152 127),(R Z6838 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4696,(R Z7843 u108 108),(R u79 Z557 79)⟩,⟨Z1493,Z5484,Z1493,Z1493⟩,⟨(R u113 Z2568 113),Z6286,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),(R (R Z6983 u70 70) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4911 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1838,(R Z5731 u96 96),Z1838,Z1838⟩,⟨(R u38 Z2765 38),(R Z6525 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3563,Z7149,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3841,(R Z7352 u94 94),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u88 Z1158 88),(R (R Z5054 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2204,(R Z6036 u70 70),Z2204,Z2204⟩,⟨Z3006,Z6739,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),Z4152,Z7683,(R u79 Z346 79)⟩,⟨(R Z1337 u94 94),(R Z5223 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,Z6882,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4746 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5539 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6348,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3345,(R Z7014 u70 70),Z3345,Z3345⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z5779,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,Z7185,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7486,(R u65 Z127 65)⟩,⟨Z1262,Z5103,Z1262,Z1262⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6066 u70 70),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u127 Z3061 127),Z6767,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z429,Z4340,(R Z7720 u94 94),Z429⟩,⟨Z1382,(R (R Z5265 u84 84) u96 96),Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z6204,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),(R (R Z6906 u70 70) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z710,(R Z4781 u84 84),Z710,Z710⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R Z5598 u96 96),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨Z2670,Z6448,Z2670,Z2670⟩,⟨Z3403,(R Z7048 u108 108),Z3403,Z3403⟩⟩,⟨⟨Z941,(R (R Z4973 u12 12) u76 76),Z941,Z941⟩,⟨(R Z1998 u40 40),Z5865,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6628,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3672,Z7236,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4018,Z7611,(R (R Z192 u76 76) u84 84)⟩,⟨Z1291,Z5137,Z1291,Z1291⟩,⟨Z2341,(R Z6091 u70 70),Z2341,Z2341⟩,⟨Z3106,Z6817,Z3106,Z3106⟩⟩,⟨⟨(R Z484 u42 42),(R Z4542 u96 96),(R Z7789 u108 108),(R Z484 u42 42)⟩,⟨Z1409,(R Z5309 u84 84),Z1409,Z1409⟩,⟨(R u113 Z2535 113),Z6244,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),(R Z6962 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4857 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5701,Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6488,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R Z7113 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z984,(R (R Z4996 u12 12) u76 76),Z984,Z984⟩,⟨(R u104 Z2074 104),Z5968,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2912,(R Z6683 u108 108),Z2912,Z2912⟩,⟨Z3733,(R Z7267 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36287 ok36287)
