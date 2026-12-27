import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672121417788) (lf 9003056017858387312648) (lf 57349)) (node (lf 85835946946058649289785356) (lf 1135014318682636312) (lf 8707854092572713254962) (lf 85835946946058649289785356)) (node (lf 17181376672) (lf 102259682132008) (lf 17181376672) (lf 17181376672)) (node (lf 1876163) (lf 1004417077119418404) (lf 1876163) (lf 1876163))) (node (node (lf 1677860873) (lf 3326211) (lf 6567788569145960087572) (lf 1677860873)) (node (lf 1368227) (lf 1135014320159031342) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 117661971955796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582820) (lf 891813887665029176) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44531361882121) (lf 3547567) (lf 6789149506826970382372) (lf 44531361882121)) (node (lf 131403384971431) (lf 95667175669776) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 138546787385420) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225344864161882050265136) (lf 1004423677276291154) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838675991) (lf 3506545) (lf 7453331375972059414570) (lf 5838675991)) (node (lf 828762948696850582) (lf 1134990677303361560) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407855819) (lf 738667311078342668) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986896951) (lf 8560036922513145774088) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1204363) (lf 139104127525053) (lf 9002749775282748817420) (lf 1204363)) (node (lf 121508719730829) (lf 327715) (lf 8707908139066776682552) (lf 121508719730829)) (node (lf 1035945575865442498) (lf 1080980466318344232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 860261) (lf 990883183862710310) (lf 860261) (lf 860261))) (node (node (lf 2885804043) (lf 3375385) (lf 945837291111579668) (lf 2885804043)) (node (lf 100617059360903) (lf 131952334995532) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 16912449632) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 909830485197799484) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 3244363) (lf 1044925280483147812) (lf 7674566190327676371080)) (node (lf 1466419) (lf 79171280273424) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1080980466318442580) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011597586640) (lf 1099005867393450088) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31337759301653) (lf 3539325) (lf 1044936275599491120) (lf 31337759301653)) (node (lf 136901614297241) (lf 119857237147676) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605901) (lf 1004413776973873164) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259515496) (lf 936823494652854280) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 303109) (lf 2105595) (lf 8560090967907697573900) (lf 303109)) (node (lf 778263) (lf 131954482479144) (lf 8560199086184591867974) (lf 778263)) (node (lf 43435877294091) (lf 117659421818926) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449944167) (lf 1062942977796333610) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797105876965343236) (lf 3309861) (lf 9002839851673342902292) (lf 9887797105876965343236)) (node (lf 57728185999399) (lf 117658683703382) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223437) (lf 981884780768084022) (lf 6510223437) (lf 6510223437)) (node (lf 131957302051044) (lf 1004418178912763974) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013723795) (lf 3473751) (lf 8560280132286187012132) (lf 12013723795)) (node (lf 12013838485) (lf 10200875032) (lf 12013838485) (lf 12013838485)) (node (lf 12618104422856248672278) (lf 1004379691844468744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 8559919828922833928200) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715631349897) (lf 10939924496) (lf 990906273405468720) (lf 101715631349897)) (node (lf 103916399648939) (lf 954848889352650780) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 1004396185324437524) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 7453313342881852227592) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11208302727) (lf 8658034785) (lf 9002920912068589207564) (lf 11208302727)) (node (lf 2214830097) (lf 14228676692) (lf 9003056054142271029322) (lf 2214830097)) (node (lf 5436448843) (lf 12483035194) (lf 5436448843) (lf 5436448843)) (node (lf 9076870068535266164902) (lf 127558314950704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301723143) (lf 3227955) (lf 8707773011286746021908) (lf 5301723143)) (node (lf 10994736874783047434250) (lf 1135043458626453624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16107839632) (lf 963886874261880908) (lf 16107839632) (lf 16107839632)) (node (lf 16040943823) (lf 1044957722653294666) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 3162467) (lf 8560118003799113007142) (lf 10268876947)) (node (lf 1098979476094877844) (lf 954846689524023320) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 136353804877976) (lf 909801897895477256) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980549875) (lf 6125057697579801018376) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 107212584583192) (lf 9002839868166017318962) (lf 14698127515)) (node (lf 16980091067) (lf 14362001448) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 8560181037701221892104) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 155655) (lf 139105067245757) (lf 6567707499954620760076) (lf 155655)) (node (lf 86322065875085) (lf 13087506460) (lf 9003074055346641010738) (lf 86322065875085)) (node (lf 696397) (lf 1135009369000722472) (lf 696397) (lf 696397)) (node (lf 1892547) (lf 1004423674189283364) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3260685) (lf 7305676346494193844244) (lf 84122371432583)) (node (lf 1315106069458231330) (lf 981891933365026870) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 61028197556295) (lf 136353669906516) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 936849883938816056) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429028706310520840) (lf 3260741) (lf 8117315080136474017828) (lf 82209907429028706310520840)) (node (lf 130853629149350) (lf 113259361976336) (lf 130853629149350) (lf 130853629149350)) (node (lf 8929188018558074372242) (lf 7896161339924160348238) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 1062972121699680338) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 3277173) (lf 8560199070791429079082) (lf 10268893331)) (node (lf 1107986125593821334) (lf 981870486713860124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191345281055680184474) (lf 765688908842614796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130791) (lf 6936741458422261956616) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 9445872513899808129212) (lf 765688905688498188) (lf 1597587)) (node (lf 8117414157133615939724) (lf 107214061027368) (lf 9002902924058358759484) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 1080983764853276712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693605) (lf 1062940778773078054) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3391773) (lf 1098959680723877908) (lf 11476770955)) (node (lf 1035927981531652258) (lf 963883575726948387) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092566125265038) (lf 1135002771931103278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792478797) (lf 990895278490615868) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936836693155217544) (lf 3391821) (lf 9002812838871671652388) (lf 936836693155217544)) (node (lf 12282388627) (lf 927820694518611984) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 1080981565830070358) (lf 14295916693) (lf 14295916693)) (node (lf 7986896979) (lf 6051162634893771505672) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428896601853558792) (lf 3441023) (lf 1062952873400696880) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 138548935098396) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 990868890211549196) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710125199416) (lf 1062924286098276360) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 10000375941) (lf 2056439) (lf 7305757406889440149516) (lf 10000375941)) (node (lf 1319063) (lf 11678277678) (lf 9003002008747719229510) (lf 1319063)) (node (lf 12175328519692063703115) (lf 138550143057966) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7449927719) (lf 122607894986800) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 3227943) (lf 8117414150532183326740) (lf 86321394720901)) (node (lf 57727649128485) (lf 1135024766928781398) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395921) (lf 1135009369000869946) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 1044957722384859206) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3539291) (lf 6789167522324991524902) (lf 14161436819)) (node (lf 12685090965) (lf 95667712540696) (lf 12685090965) (lf 12685090965)) (node (lf 14430134423) (lf 1004392885984198664) (lf 14430134423) (lf 14430134423)) (node (lf 68727597867109) (lf 666607514862911496) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6789122479188201341064) (lf 107212048007184) (lf 990907372917112880) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 9298122869240100470812) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944788) (lf 1004403881905946644) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056315) (lf 8707691939896383438856) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 2105597) (lf 9002947933666353479692) (lf 11208417415)) (node (lf 6509830161) (lf 1335392) (lf 8707854109065387671632) (lf 6509830161)) (node (lf 5167996941) (lf 13825065036) (lf 5167996941) (lf 5167996941)) (node (lf 8121032807) (lf 134155384815664) (lf 8121032807) (lf 8121032807))) (node (node (lf 11745239183) (lf 3359031) (lf 8707800032884510294036) (lf 11745239183)) (node (lf 837765199679471754) (lf 702640709391581200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 1117009263874179148) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 1099000918181838922) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 3342691) (lf 8560136018197622521894) (lf 10537345173)) (node (lf 31339772796967) (lf 1134990677303197720) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 945830694914506760) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 6936714436824497684488) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111115) (lf 878297595049787416) (lf 9002857882564526833714) (lf 14698111115)) (node (lf 2072765) (lf 16643981352) (lf 2072765) (lf 2072765)) (node (lf 12987084341976450695200) (lf 1062930883168428052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 8707773004689676255240) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 8559955859918876213260) (lf 1138821)) (node (lf 121508719730843) (lf 927848736091652124) (lf 8707755016679445807160) (lf 121508719730843)) (node (lf 1459221260487196676) (lf 6443073576) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1925283) (lf 1062972118612672548) (lf 1925283) (lf 1925283))) (node (node (lf 79174032212100) (lf 3440913) (lf 8117333085738890510356) (lf 79174032212100)) (node (lf 15369281669) (lf 927848738104918074) (lf 15369281669) (lf 15369281669)) (node (lf 114912858300615) (lf 136353804124246) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 1044936275599548472) (lf 7181262891) (lf 7181262891))) (node (node (lf 79724190736521) (lf 3211591) (lf 8707628904894762926116) (lf 79724190736521)) (node (lf 26941189333009) (lf 9664462864) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820755) (lf 8855401038958056620110) (lf 6241820755) (lf 6241820755)) (node (lf 132507057856721) (lf 1044957723861254236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 3375481) (lf 891810587452260400) (lf 12282159251)) (node (lf 66524279136281) (lf 1134992876326158364) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1004400582834143244) (lf 1810525) (lf 1810525)) (node (lf 16577880247) (lf 8560054936911655288840) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 1056879) (lf 846753699786522636) (lf 1409359877)) (node (lf 270359) (lf 13086851112) (lf 8707773033276978577468) (lf 270359)) (node (lf 7047012361) (lf 1117024657037197352) (lf 7047012361) (lf 7047012361)) (node (lf 15906709733) (lf 122606955397162) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3359007) (lf 7748434233061047418900) (lf 11476885643)) (node (lf 26940786663461) (lf 1080977171206242382) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412365) (lf 9298239972726016966702) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 1044957721713770556) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3422724115) (lf 3162451) (lf 8707691955289546227748) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 981863890047156240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482325) (lf 1135026961187078234) (lf 16443482325) (lf 16443482325)) (node (lf 16577896691) (lf 6567671468958578475016) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893333) (lf 13086556195) (lf 1044943972181000240) (lf 10268893333)) (node (lf 67624059232299) (lf 9297996768450533867548) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057693) (lf 1062926485121916940) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 7453286321284087955464) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 2023647) (lf 7674737324360576057356) (lf 1105927)) (node (lf 1269903) (lf 13087719478) (lf 8117504252211544850506) (lf 1269903)) (node (lf 12175328519692063694858) (lf 116560447045686) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577798375) (lf 111057050353712) (lf 16577798375) (lf 16577798375))) (node (node (lf 85771571798154) (lf 3162411) (lf 7674737328758622568468) (lf 85771571798154)) (node (lf 31339370061833) (lf 1117012567442522202) (lf 31339370061833) (lf 31339370061833)) (node (lf 7583965201) (lf 8855419042361449857082) (lf 7583965201) (lf 7583965201)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496389) (lf 3318163) (lf 846767993437683750) (lf 15944596496389)) (node (lf 16443187349) (lf 113259898847256) (lf 16443187349) (lf 16443187349)) (node (lf 118211661586583) (lf 122604673695752) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681428) (lf 7305577260705321746440) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959660571) (lf 89619862126608) (lf 1044956066809086000) (lf 3959660571)) (node (lf 1126003273486450842) (lf 9150666010240467468316) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763703452) (lf 1004411578487455764) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615675) (lf 7674692286165279014920) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122313) (lf 3162371) (lf 8707908114877520871436) (lf 1122313)) (node (lf 10805780625) (lf 16107724912) (lf 9003056058540317540434) (lf 10805780625)) (node (lf 6241787981) (lf 786508) (lf 6241787981) (lf 6241787981)) (node (lf 66528037642281) (lf 1004413779524010034) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222791) (lf 3277113) (lf 9002956945263654748180) (lf 11745222791)) (node (lf 8633913991695749628042) (lf 79169937801232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469814947858) (lf 1080981565829988428) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129856913457) (lf 1004423677142073424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312389) (lf 3260781) (lf 8560199068592405823526) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 9298086838244058185752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 1044909887320743944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547861) (lf 8560027915313891016712) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 107212584878104) (lf 9002902918560800620594) (lf 15944730714125)) (node (lf 516151) (lf 95663954444328) (lf 516151) (lf 516151)) (node (lf 942181) (lf 1004396186398179364) (lf 942181) (lf 942181)) (node (lf 70926889558125) (lf 8707800026287440527368) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1138823) (lf 141304224522429) (lf 738667307924226060) (lf 1138823)) (node (lf 121508719763613) (lf 107212853477404) (lf 8560226100085774745656) (lf 121508719763613)) (node (lf 47834057990151) (lf 1080977167783411752) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3227925) (lf 828743699055116308) (lf 1138699)) (node (lf 56628540153895) (lf 116553870311459) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912858267791) (lf 136354072559706) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726059) (lf 1062972119954849848) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 3424585) (lf 891802890870849572) (lf 114908697043081)) (node (lf 1369121227842846736) (lf 927820693310636048) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5704933397) (lf 1135020364117311566) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011731837160) (lf 1099000919389798492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 3187075) (lf 1098976173398310960) (lf 14429905047)) (node (lf 12416639129) (lf 10469605404) (lf 12416639129) (lf 12416639129)) (node (lf 53332555816989) (lf 1004406080392364044) (lf 53332555816989) (lf 53332555816989)) (node (lf 9150697582724241866934) (lf 828737101985349640) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483134469) (lf 1007711) (lf 990868890009862156) (lf 2483134469)) (node (lf 221199) (lf 119859854393384) (lf 8560280145480326545468) (lf 221199)) (node (lf 1477237857751449608) (lf 102266258800686) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15906676901) (lf 1004418177033715754) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 3178789) (lf 6936804515414115024916) (lf 15944059559947)) (node (lf 31339370061863) (lf 116559172075604) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436465169) (lf 100062001201206) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091627) (lf 1004413780866187334) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3293523) (lf 7674737337554715590692) (lf 10134659219)) (node (lf 16443187379) (lf 702645109854011416) (lf 16443187379) (lf 16443187379)) (node (lf 1098999269653364884) (lf 1135043453861691488) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 7453115184498247565320) (lf 16577880275) (lf 16577880275))) (node (node (lf 88520954912905) (lf 878285499884830736) (lf 990902974870536240) (lf 88520954912905)) (node (lf 94902964506261946789871642) (lf 85768350040092) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718491165) (lf 738671709124853780) (lf 68725718491165) (lf 68725718491165)) (node (lf 16712114409) (lf 8560090965708674318344) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2617368583) (lf 8658067577) (lf 7674755338759085572108) (lf 2617368583)) (node (lf 1826959) (lf 1335372) (lf 8560235117180634153034) (lf 1826959)) (node (lf 981897982089117834) (lf 136351656640566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 122609640030256) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3359023) (lf 8707754996888236507156) (lf 3154255887)) (node (lf 89464347826474012186542088) (lf 136352529055840) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14027440272) (lf 954876376337989708) (lf 14027440272) (lf 14027440272)) (node (lf 16175194347) (lf 1004418179181199434) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 3473761) (lf 1098969576328527910) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 131951596797976) (lf 16443023509) (lf 16443023509)) (node (lf 16711868569) (lf 846751500964691976) (lf 16711868569) (lf 16711868569)) (node (lf 139104933028083) (lf 8117233999950018412552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 1116999919636250640) (lf 1099005860212703280) (lf 6107389979)) (node (lf 68723570860061) (lf 12482723880) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1004417076045676564) (lf 778331) (lf 778331)) (node (lf 16980599003) (lf 8707709954294892953608) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13745036271621) (lf 3260675) (lf 738671705970737172) (lf 13745036271621)) (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 7315628109) (lf 13825212494) (lf 7315628109) (lf 7315628109)) (node (lf 136905372803303) (lf 1044932977064927282) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3506491) (lf 8707908119275567382548) (lf 1187857)) (node (lf 61026049810447) (lf 79171279978512) (lf 61026049810447) (lf 61026049810447)) (node (lf 133605092925651) (lf 1117012562409111628) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722499121) (lf 1062972121565462608) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 3375473) (lf 9003056034351061729318) (lf 1237015)) (node (lf 101717107859607) (lf 963853889584152600) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 1098953083654496264) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147495) (lf 6567788562548890320904) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 981891931351760920) (lf 9002947954557074407474) (lf 33537050976269)) (node (lf 12617973920) (lf 927841584031383592) (lf 12617973920) (lf 12617973920)) (node (lf 13060808272824844976162) (lf 1004411579561197604) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 68727329235005) (lf 8560280116893024223240) (lf 68727329235005) (lf 68727329235005)))))) (node (node (node (node (node (lf 90117) (lf 114852675792886373586534460) (lf 9003074032256896827400) (lf 90117)) (node (lf 85837127537679366701088780) (lf 107212853018652) (lf 9003001997752602951730) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 102261024309288) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 945846088077295652) (lf 1876131) (lf 1876131))) (node (node (lf 2751602697) (lf 3211529) (lf 9002758786880050085908) (lf 2751602697)) (node (lf 1400995) (lf 107214598144054) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 119860995244116) (lf 1695823) (lf 1695823)) (node (lf 136355080093924) (lf 1004411580903374904) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 44533509398541) (lf 3178821) (lf 6936723459416915230756) (lf 44533509398541)) (node (lf 131403384971407) (lf 100065222246416) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 1117024657037197388) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991998988336) (lf 1044950569250971730) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3691175955) (lf 3539313) (lf 8560136020396645777450) (lf 3691175955)) (node (lf 1107986675685277862) (lf 10469310492) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 1004392886252634124) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798647) (lf 9002758780282980319240) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 6936723446222775697420) (lf 1335435)) (node (lf 6936696433977169445004) (lf 1335336) (lf 9003056044246666379320) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 1117009263874179112) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258149) (lf 1004423674323501094) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3424537) (lf 990873288056373268) (lf 5033517067)) (node (lf 127005875364007) (lf 136352529055820) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297862) (lf 136355548954736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 1004413780195098684) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 3260747) (lf 1062939679261065252) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 1080943082922934288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852433429) (lf 1135023662652194900) (lf 7852433429) (lf 7852433429)) (node (lf 1990771) (lf 1099008059235991647) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 3359103) (lf 936852081955274800) (lf 31337759285257)) (node (lf 1515673) (lf 10469769244) (lf 1515673) (lf 1515673)) (node (lf 51133398229021) (lf 936825694683004940) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872528070710259515448) (lf 945830694041813000) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 9463472261) (lf 2105591) (lf 9002812825677532119052) (lf 9463472261)) (node (lf 778255) (lf 136350381572136) (lf 8560226107782356140102) (lf 778255)) (node (lf 58829979623499) (lf 11677728814) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274567) (lf 1062972119015325738) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474035109892) (lf 3326245) (lf 7305757411287486660628) (lf 9887797112474035109892)) (node (lf 57727112241161) (lf 117660831187030) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965261) (lf 1080963973644025910) (lf 7583965261) (lf 7583965261)) (node (lf 138554573168874) (lf 990900776048754758) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14161207443) (lf 3359067) (lf 8707908128071660404772) (lf 14161207443)) (node (lf 16443138213) (lf 927825091356852248) (lf 16443138213) (lf 16443138213)) (node (lf 12618104422856248573974) (lf 666607518017028104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9224480056519836713138) (lf 8707493781512778776584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805780617) (lf 13087408144) (lf 1044949469739221040) (lf 10805780617)) (node (lf 138001394393267) (lf 9298113862040845713436) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 81370236190740) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018041) (lf 7674674271766769500168) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13355786375) (lf 8657969249) (lf 8117504218126684389388) (lf 13355786375)) (node (lf 6509830173) (lf 14362632278) (lf 9003074068540780544074) (lf 6509830173)) (node (lf 59928820162635) (lf 131953878499386) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 129749620613168) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3277107) (lf 9002920916466635718676) (lf 5301985295)) (node (lf 10994736881380117200906) (lf 83572547584016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 981901273039798348) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1062960569982378058) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 3228003) (lf 7305757421183091310630) (lf 10537312403)) (node (lf 1098981675118133396) (lf 963853888912982040) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 136353804877976) (lf 1004413776705437704) (lf 136353804877976) (lf 136353804877976)) (node (lf 16443662549) (lf 6272631650169745866760) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 10200834072) (lf 8117414167024857743410) (lf 12550627475)) (node (lf 12685107357) (lf 14630469672) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 8707754990291166740488) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 155659) (lf 139105067180253) (lf 7453151215494289850380) (lf 155659)) (node (lf 121506572230805) (lf 878297595318222876) (lf 7453376419664914595896) (lf 121506572230805)) (node (lf 827469) (lf 113254932774952) (lf 827469) (lf 827469)) (node (lf 1892515) (lf 1044925280483532836) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3293453) (lf 7453250299084138692628) (lf 84122371432581)) (node (lf 10773348921001831055364) (lf 1080971125167358006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 43435743043599) (lf 138552693194836) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 1004417078461595704) (lf 7449976939) (lf 7449976939))) (node (node (lf 82209907429036952849072140) (lf 3293509) (lf 8560036937906308562980) (lf 82209907429036952849072140)) (node (lf 130853629149326) (lf 116557896908816) (lf 130853629149326) (lf 130853629149326)) (node (lf 8929206032956583854226) (lf 954876377143345230) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107217) (lf 1098993765584724050) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 3309941) (lf 8560226092389193351210) (lf 10268893319)) (node (lf 1515577) (lf 85768349745180) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1004396184787566604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130775) (lf 7305676339897124077576) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 7674611223571009454092) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 100066497314856) (lf 7674755365147364638780) (lf 8117414155484147122316)) (node (lf 663623) (lf 131948912312360) (lf 663623) (lf 663623)) (node (lf 958565) (lf 1062972118746890278) (lf 958565) (lf 958565))) (node (node (lf 13624254603) (lf 3440925) (lf 7305712375291212873748) (lf 13624254603)) (node (lf 1035923583015338118) (lf 963883583041880142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 927837187193028654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 1004423675799896124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 3359055) (lf 7674674287159932289060) (lf 1204243)) (node (lf 16308953267) (lf 954842292282884112) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206611) (lf 1135024762163822678) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332435) (lf 6124949611188743929864) (lf 8255332435) (lf 8255332435))) (node (node (lf 10330428900450345598984) (lf 3506559) (lf 1098981670956531760) (lf 10330428900450345598984)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 1004423672578670604) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554793) (lf 1098953083654111240) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074117765) (lf 2056431) (lf 7674692288364302270476) (lf 11074117765)) (node (lf 1319055) (lf 13087653934) (lf 8707908146763358076998) (lf 1319055)) (node (lf 12175256455500821782538) (lf 102266795671606) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7986798663) (lf 122608163455024) (lf 7986798663) (lf 7986798663))) (node (node (lf 702640716170477700) (lf 3260711) (lf 8560136008302017871892) (lf 702640716170477700)) (node (lf 31338833158153) (lf 119857706958938) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843418129) (lf 963872581281824826) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211051) (lf 1062958370959122502) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 8707628905994274553894) (lf 7748434236364146507923)) (node (lf 16443220153) (lf 100065759117336) (lf 16443220153) (lf 16443220153)) (node (lf 16577650887) (lf 747672311309844488) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867093) (lf 6567707497755597504520) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 927831143100301328) (lf 1044950569250865200) (lf 1269787)) (node (lf 138001260044443) (lf 981870487116922908) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510666338460) (lf 846758098034458644) (lf 121510666338460) (lf 121510666338460)) (node (lf 8389615731) (lf 9002839845076273135624) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13355901063) (lf 17249018097) (lf 9002956940865608237068) (lf 13355901063)) (node (lf 10805813401) (lf 1597536) (lf 8707908152260916215888) (lf 10805813401)) (node (lf 59929625469003) (lf 14227767372) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642341) (lf 891810589130145842) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892722831) (lf 3424567) (lf 9002947938064399990804) (lf 13892722831)) (node (lf 1053944579064422562) (lf 85771570872336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 1135023662652096588) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 945870277333106768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 3211625) (lf 8560181054193896308774) (lf 117108525703317)) (node (lf 65424633258007) (lf 7822347312344609701912) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 1004418174752014344) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114389) (lf 7453223270889304653832) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698373275) (lf 878301993096364056) (lf 7674737345251296985138) (lf 14698373275)) (node (lf 16980091037) (lf 16912449576) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095471648) (lf 1062972117538930708) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727732084845) (lf 9002920909869565952008) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1204357) (lf 141304224719069) (lf 8707529812508821061644) (lf 1204357)) (node (lf 88521223348365) (lf 963877533110681628) (lf 9002902921859335503928) (lf 88521223348365)) (node (lf 1630279) (lf 138546787221544) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1098968476817285156) (lf 1990851) (lf 1990851))) (node (node (lf 83572078723204) (lf 3457297) (lf 8560054943508725055508) (lf 83572078723204)) (node (lf 125355399856260) (lf 963877535123947578) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405666967755) (lf 138552827412566) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 1044936275599810616) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 3227975) (lf 801730896981262372) (lf 114908697059469)) (node (lf 62125695688745) (lf 131951059927056) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045651) (lf 981897974907617358) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347153) (lf 1062970465587028060) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429642899) (lf 3424633) (lf 936846584397054000) (lf 14429642899)) (node (lf 66524279021593) (lf 95667980976156) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817045) (lf 828739303625916428) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781975) (lf 8707628889501600137224) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 1056863) (lf 891789696731316236) (lf 2483101701)) (node (lf 270351) (lf 113262784528424) (lf 8560226102284798001212) (lf 270351)) (node (lf 860241) (lf 1135039055815114792) (lf 860241) (lf 860241)) (node (lf 16443580645) (lf 846770194809847850) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624369291) (lf 3440927) (lf 8117369114535909539860) (lf 13624369291)) (node (lf 31338833174565) (lf 1080977173353726030) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523155985) (lf 837769591349788726) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429788193594314408012) (lf 1062972120223285308) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5570207763) (lf 3195219) (lf 7453331372673524531236) (lf 5570207763)) (node (lf 12685090995) (lf 1080943082923098128) (lf 12685090995) (lf 12685090995)) (node (lf 14832803989) (lf 9298239996915272777818) (lf 14832803989) (lf 14832803989)) (node (lf 16846332147) (lf 6789032397843495747592) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462601) (lf 1597475) (lf 1062958370958917680) (lf 101715094462601)) (node (lf 32439015923739) (lf 954848888547278876) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 1062972117002059788) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712130745) (lf 7674647250169005228040) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1006706695) (lf 1958111) (lf 8560181039900245147660) (lf 1006706695)) (node (lf 1826971) (lf 12483584058) (lf 8560226109981379395658) (lf 1826971)) (node (lf 129207314800843) (lf 117659958689846) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 122609103093808) (lf 15638257863) (lf 15638257863))) (node (node (lf 85771370446980) (lf 3244331) (lf 7748524305053594992660) (lf 85771370446980)) (node (lf 57728186064937) (lf 1135026965952036954) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192721) (lf 9150666026733141884986) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960495) (lf 936859779543466058) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190542357) (lf 3375457) (lf 936839987327270950) (lf 46731190542357)) (node (lf 12684927125) (lf 116558433779736) (lf 12684927125) (lf 12684927125)) (node (lf 9076798001593970114710) (lf 801715506838388744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724918087124272316500) (lf 7453151213295266594824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107144219) (lf 107212048171024) (lf 1062970465587003440) (lf 6107144219)) (node (lf 1126003273486385306) (lf 9298275991627431346204) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138553297895580) (lf 909808494965243924) (lf 138553297895580) (lf 138553297895580)) (node (lf 8255135803) (lf 7748479262460251439112) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 9003056020057410568204) (lf 13745036271623)) (node (lf 1319065) (lf 16644333688) (lf 8707908158857985982556) (lf 1319065)) (node (lf 7315529805) (lf 16107044940) (lf 7315529805) (lf 7315529805)) (node (lf 7584161833) (lf 936846585403932722) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892706439) (lf 3359035) (lf 8560280123490093989908) (lf 13892706439)) (node (lf 1433647) (lf 927820693310341136) (lf 1433647) (lf 1433647)) (node (lf 12470512453668838203410) (lf 1135024762163740748) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129722695761) (lf 1044949469739343952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474325) (lf 3309933) (lf 8560226090190170095654) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 8043735262827291246616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1044957718224109576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298276040563618513108) (lf 8707601867903835865096) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 33537051025429) (lf 927848735823216664) (lf 8560199075189475590194) (lf 33537051025429)) (node (lf 516143) (lf 1116988373152940072) (lf 516143) (lf 516143)) (node (lf 876647) (lf 122606552743972) (lf 876647) (lf 876647)) (node (lf 70926889558077) (lf 9002947931467330224136) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1204359) (lf 139104664527069) (lf 6789140486433576091660) (lf 1204359)) (node (lf 103914386137229) (lf 1080971123422527516) (lf 9002956965054864048184) (lf 103914386137229)) (node (lf 12027736550504854511622) (lf 1117005965339246632) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 936839988334166054) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3277077) (lf 846758097833033748) (lf 1006739467)) (node (lf 56628540137479) (lf 119859854393420) (lf 56628540137479) (lf 56628540137479)) (node (lf 131405532717255) (lf 138553095848026) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 1098979471933562936) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 3457353) (lf 909817289648767012) (lf 114909770817677)) (node (lf 11216124826914795094032) (lf 954842291477512208) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135158293) (lf 8043744303011894837332) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 1062977062656868447) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 891813885987192880) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 113260167282716) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294605) (lf 891789698409218060) (lf 51133398294605) (lf 51133398294605)) (node (lf 2039929) (lf 846751500763267080) (lf 2039929) (lf 2039929)))) (node (node (node (lf 106501) (lf 974959) (lf 1044912086343614476) (lf 106501)) (node (lf 778267) (lf 10939531304) (lf 8707908141265799938108) (lf 778267)) (node (lf 1663051) (lf 11677564974) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1004423674591936554) (lf 16443547813) (lf 16443547813))) (node (node (lf 42332338626571) (lf 3195173) (lf 7748461254658811691028) (lf 42332338626571)) (node (lf 26940786663433) (lf 116561319559252) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 927841585239539766) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 936857580520210502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3342675) (lf 8560181053094384680996) (lf 10403094675)) (node (lf 12685041829) (lf 8043483061248158040088) (lf 12685041829) (lf 12685041829)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7674476113383164837896) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805780629) (lf 878287698908119056) (lf 1044946171204288560) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1134992876326453276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726983244) (lf 1004392886789505044) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 136905641238713) (lf 8707664918298619166728) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4765048839) (lf 8658067569) (lf 8117477196528920117260) (lf 4765048839)) (node (lf 999887088542466190) (lf 1597516) (lf 8560280153176907939914) (lf 999887088542466190)) (node (lf 1053955576127045770) (lf 138550679928886) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 120952655151152) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3522863) (lf 9002902902068126203924) (lf 5301739535)) (node (lf 89464347826477860678582280) (lf 138549404860512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131955422773392) (lf 963883575726948428) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194343) (lf 990902975072010314) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046450943836164) (lf 3490145) (lf 9002812839971183280166) (lf 10182981046450943836164)) (node (lf 846777896962130068) (lf 136349643374616) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16711852185) (lf 846751503112175624) (lf 16711852185) (lf 16711852185)) (node (lf 136905641320661) (lf 8559955857719852957704) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361555) (lf 1135014318145765392) (lf 1099008059235991600) (lf 10537361555)) (node (lf 1423205656064114716) (lf 622632) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 778327) (lf 945837291984273428) (lf 778327) (lf 778327)) (node (lf 16980598971) (lf 9002857859474782650376) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1140924421) (lf 3285391) (lf 8117306064141126238228) (lf 1140924421)) (node (lf 352291) (lf 878301994572759086) (lf 352291) (lf 352291)) (node (lf 6241755149) (lf 131955220676686) (lf 6241755149) (lf 6241755149)) (node (lf 136905372803301) (lf 1044957721042681906) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854093) (lf 3522875) (lf 9003056024455457079316) (lf 26939175854093)) (node (lf 61026049777679) (lf 1080943082922639376) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605361361107) (lf 1135026961187029068) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084153393) (lf 1098992666073096272) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1677910035) (lf 3441009) (lf 8560090984400371990570) (lf 1677910035)) (node (lf 135802102669479) (lf 8855401009271242670104) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1099000913752653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 107212585041944) (lf 8560235103986494619698) (lf 51129237020685)) (node (lf 17181409464) (lf 981884780365135912) (lf 17181409464) (lf 17181409464)) (node (lf 1892581) (lf 909817291058266148) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 8707854069482969071624) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 155653) (lf 139105067245805) (lf 6272559594774731063308) (lf 155653)) (node (lf 85837127663781805736280084) (lf 10469269532) (lf 8707908135768241799218) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 1080966172666970152) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004418176631062564) (lf 1925351) (lf 1925351))) (node (node (lf 2751668233) (lf 3178765) (lf 765693303735009300) (lf 2751668233)) (node (lf 1466531) (lf 927848737836482614) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 14227865684) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549880550) (lf 909828286174543928) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 44533509398537) (lf 3195205) (lf 7453232293481722200100) (lf 44533509398537)) (node (lf 131403384938639) (lf 102264245534736) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 1135039055815114828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991730552880) (lf 1044957723190165586) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838659603) (lf 3178869) (lf 8560181056392919564330) (lf 5838659603)) (node (lf 1107986675685277846) (lf 819740897712603164) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855771) (lf 747674510333100044) (lf 138003407855771) (lf 138003407855771)) (node (lf 7986667575) (lf 765686706665242632) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 9445872513900345131196) (lf 7674593209172499939340) (lf 1597579)) (node (lf 8117288054694580748428) (lf 1597480) (lf 8560181066288524214332) (lf 8117288054694580748428)) (node (lf 1035941177349128326) (lf 1135023662652096552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852630117) (lf 1044926379995160614) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3490073) (lf 1044916484390125588) (lf 9597722763)) (node (lf 127005875298439) (lf 138546787221539) (lf 127005875298439) (lf 127005875298439)) (node (lf 8191291231262545068174) (lf 138554572243056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 936852082962071612) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 936836693155233932) (lf 3293515) (lf 1098968476816900132) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 1134986279256686608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832804051) (lf 981902372954128470) (lf 14832804051) (lf 14832804051)) (node (lf 7852679251) (lf 1099008066416705644) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330320810210796666888) (lf 3383707) (lf 990895278289027120) (lf 10330320810210796666888)) (node (lf 2039993) (lf 131951865233436) (lf 2039993) (lf 2039993)) (node (lf 68725718605853) (lf 945832893937762316) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872496543863466164280) (lf 990866690986606600) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 10000343173) (lf 2105583) (lf 7674674273965792755724) (lf 10000343173)) (node (lf 86441664369572614215221262) (lf 136352529055784) (lf 9002947965552190685254) (lf 86441664369572614215221262)) (node (lf 50032947060747) (lf 131953073193006) (lf 50032947060747) (lf 50032947060747)) (node (lf 7047274535) (lf 1098971775352168490) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474236461060) (lf 3162407) (lf 7453331363877431509012) (lf 9887797112474236461060)) (node (lf 31339370061861) (lf 1080981571400237142) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436448785) (lf 102261024456762) (lf 5436448785) (lf 5436448785)) (node (lf 138554371817700) (lf 1004423676470984774) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013756563) (lf 3391835) (lf 9003056033251550101540) (lf 12013756563)) (node (lf 16443138197) (lf 963853888912687128) (lf 16443138197) (lf 16443138197)) (node (lf 14430134471) (lf 1004384089891045384) (lf 14430134471) (lf 14430134471)) (node (lf 2007157) (lf 9002641686692668473352) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 878297594512916496) (lf 1062963868517138480) (lf 12416458905)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 122605479002132) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712016057) (lf 8117396129536604045320) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11208351879) (lf 17249050873) (lf 8560226075896518934540) (lf 11208351879)) (node (lf 2214797329) (lf 14362894422) (lf 8560235120479169036368) (lf 2214797329)) (node (lf 6241755211) (lf 136351925076026) (lf 6241755211) (lf 6241755211)) (node (lf 66528037642343) (lf 129757338239024) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956875) (lf 3309875) (lf 7748569341049868779540) (lf 9731956875)) (node (lf 102816082649227) (lf 7895891089861657165840) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 116554675683404) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 1062972121162809418) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 3260771) (lf 7453331373773036159014) (lf 14295408787)) (node (lf 1098981675520786580) (lf 981868287690899480) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16644751512) (lf 936823495659749384) (lf 16644751512) (lf 16644751512)) (node (lf 139104933028069) (lf 738665108900970504) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 10939990040) (lf 8560136024794692288562) (lf 14698111123)) (node (lf 16980091067) (lf 786472) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695248) (lf 1044916484390510612) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16846119099) (lf 9002902895471056437256) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 9518673074317735018500) (lf 139105067180221) (lf 7748299120674179547148) (lf 9518673074317735018500)) (node (lf 103914386186381) (lf 878301993364799516) (lf 7674737348549831868472) (lf 103914386186381)) (node (lf 630789) (lf 116553870311464) (lf 630789) (lf 630789)) (node (lf 1990891) (lf 1044957720103157796) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 3326221) (lf 7674611227969055965204) (lf 684626317392527492)) (node (lf 10773348921001831055364) (lf 1116999922186387510) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 14362083414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 990893079467360312) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849072136) (lf 3342661) (lf 8707610890496253411364) (lf 82209907429036952849072136)) (node (lf 130853629116558) (lf 117657408552976) (lf 130853629116558) (lf 130853629116558)) (node (lf 8929206034056095482002) (lf 8043744299713359953998) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192074449) (lf 1099000918718709842) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282175639) (lf 3342709) (lf 8707908131370195288106) (lf 12282175639)) (node (lf 31339772715033) (lf 1080949679992406044) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 76972189679628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130743) (lf 7453250292487068925960) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1089541) (lf 9445872510601273245884) (lf 801717702841729036) (lf 1089541)) (node (lf 8117414157133615890572) (lf 107214597963816) (lf 8117477222917199183932) (lf 8117414157133615890572)) (node (lf 860231) (lf 136347495694376) (lf 860231) (lf 860231)) (node (lf 7852564517) (lf 1098969576328912934) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3490077) (lf 7453286327881157722132) (lf 11476787339)) (node (lf 1035927981061849222) (lf 113260637192270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 8855392014166615818286) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 1044938474622804028) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3440975) (lf 8117396144929766834212) (lf 1543675923)) (node (lf 12550824083) (lf 9298113855443775946768) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 1080983764853325914) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255332403) (lf 6272523563778688778248) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330428900450345582600) (lf 3539327) (lf 909835981346619440) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 819740899189112860) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 1044912086343999500) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130805) (lf 6936777487219280986120) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 11074183301) (lf 2056415) (lf 8560136003903971360780) (lf 11074183301)) (node (lf 1826977) (lf 12214255651) (lf 9003056051943247773766) (lf 1826977)) (node (lf 12175328513094859710474) (lf 12214435894) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 6912794663) (lf 108858027065392) (lf 6912794663) (lf 6912794663))) (node (node (lf 702640716170477700) (lf 3309863) (lf 9002857866071852417044) (lf 702640716170477700)) (node (lf 57728185999397) (lf 119859854442586) (lf 57728185999397) (lf 57728185999397)) (node (lf 7584096337) (lf 9298122885732774887482) (lf 7584096337) (lf 7584096337)) (node (lf 7584211047) (lf 1062972120894373958) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3244381) (lf 801731996492890150) (lf 1220629)) (node (lf 12416491669) (lf 102264782405656) (lf 12416491669) (lf 12416491669)) (node (lf 14430036119) (lf 765686709819359240) (lf 14430036119) (lf 14430036119)) (node (lf 112434676557187077582389332) (lf 6789068426640514777096) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946378259) (lf 927848735286345744) (lf 1062964968028782640) (lf 1946378259)) (node (lf 846779546229620890) (lf 9298140883638609985564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135028616763703452) (lf 1004406080929234964) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615723) (lf 7305757404690416893960) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13356032135) (lf 2105593) (lf 8560280119092047478796) (lf 13356032135)) (node (lf 10805813393) (lf 16107044899) (lf 9003056057440805912656) (lf 10805813393)) (node (lf 51132458688525) (lf 14362001484) (lf 51132458688525) (lf 51132458688525)) (node (lf 7047258153) (lf 1004411580500721714) (lf 7047258153) (lf 7047258153))) (node (node (lf 11745222795) (lf 3506487) (lf 8117513229723985657876) (lf 11745222795)) (node (lf 1053937981793255562) (lf 9664004112) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512453668972429395) (lf 981902372551442508) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1974385) (lf 1004418179583852624) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3178861) (lf 8707755006783841157158) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 7896134288639582126104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 990866691188293640) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549861) (lf 7674584199774221926408) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 878304192119652376) (lf 8560181060790966075442) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 95662612267048) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450596896) (lf 1098959680724262932) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727732084797) (lf 8117504215927661133832) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 9002677717688710758412) (lf 1335429)) (node (lf 121506840682645) (lf 981870486713819164) (lf 8560199078488010473528) (lf 121506840682645)) (node (lf 5839118407) (lf 954876376337989672) (lf 5839118407) (lf 5839118407)) (node (lf 1990819) (lf 1099000915631702052) (lf 1990819) (lf 1990819))) (node (node (lf 83572548509830) (lf 3522833) (lf 9002776801278559600660) (lf 83572548509830)) (node (lf 1368103) (lf 981891933633462330) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 14630518874) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 1044957721445335096) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 3293511) (lf 828752495148138532) (lf 114908697059465)) (node (lf 62125695688721) (lf 136349106503696) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995624981) (lf 1080977167783559246) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419314385) (lf 1062972122370768988) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 3449251) (lf 1044932977064558640) (lf 12282159239)) (node (lf 11511308765289750265880) (lf 100066027552796) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817037) (lf 1004403881369075724) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781943) (lf 9002776794681489833992) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 73733) (lf 1007735) (lf 909804095509233676) (lf 73733)) (node (lf 778273) (lf 116561319460904) (lf 8707800054874742849596) (lf 778273)) (node (lf 663561) (lf 1135043453861691432) (lf 663561) (lf 663561)) (node (lf 15638241445) (lf 1004411579963850794) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3490079) (lf 8560090972305744085012) (lf 13624500363)) (node (lf 22542605918217) (lf 1117005970372755534) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223439) (lf 8855274924974350483510) (lf 6510223439) (lf 6510223439)) (node (lf 13429788191944845590604) (lf 1099000917242314812) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570256915) (lf 3227987) (lf 8560136017098110894116) (lf 5570256915)) (node (lf 12416606373) (lf 85772107743256) (lf 12416606373) (lf 12416606373)) (node (lf 16443416725) (lf 9298276025712291807322) (lf 16443416725) (lf 16443416725)) (node (lf 16443662547) (lf 6936606350433440595976) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893321) (lf 107214597963811) (lf 1098987168514752560) (lf 10268893321)) (node (lf 67623924949035) (lf 963856087936237596) (lf 67623924949035) (lf 67623924949035)) (node (lf 51132995575837) (lf 1098955282677751820) (lf 51132995575837) (lf 51132995575837)) (node (lf 141303956283625) (lf 7748434226463977652232) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617319431) (lf 1153058960071049438) (lf 8707754992490189996044) (lf 2617319431)) (node (lf 1237135) (lf 13087752250) (lf 8707800062571324244042) (lf 1237135)) (node (lf 120410416439435) (lf 12214599734) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257831) (lf 114355585286192) (lf 15638257831) (lf 15638257831))) (node (node (lf 85771571798148) (lf 3309867) (lf 8117459186528457113620) (lf 85771571798148)) (node (lf 57727649128457) (lf 131952334995552) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178595473) (lf 9298239979323086733370) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927727) (lf 1004417079669555274) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 990883183661023270) (lf 83418980732527781374738436)) (node (lf 16443220133) (lf 117657945423896) (lf 16443220133) (lf 16443220133)) (node (lf 16711868629) (lf 828737104602660872) (lf 16711868629) (lf 16711868629)) (node (lf 13724936101522781798484) (lf 7674512142180183867400) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959644171) (lf 1080953530431176720) (lf 1098999263142838320) (lf 3959644171)) (node (lf 1126002723126591642) (lf 11677319208) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 1004413777510744084) (lf 1826911) (lf 1826911)) (node (lf 16980599027) (lf 8117414143935113560072) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1140924423) (lf 3195139) (lf 9003074034455920082956) (lf 1140924423)) (node (lf 1319057) (lf 16644595832) (lf 9003056064037875679324) (lf 1319057)) (node (lf 5436448781) (lf 16643981388) (lf 5436448781) (lf 5436448781)) (node (lf 8121032745) (lf 1004417078058942514) (lf 8121032745) (lf 8121032745))) (node (node (lf 13892968591) (lf 3391803) (lf 8707854076080038838292) (lf 13892968591)) (node (lf 26941189349415) (lf 954842291477217296) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470512453668972421138) (lf 119853210615884) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 62129722695729) (lf 1044957723055947856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 3342701) (lf 8560280133385698639910) (lf 14295408773)) (node (lf 101717107957927) (lf 9298113859841822457880) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 1062924286098661384) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023543) (lf 9002749773083725561864) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 963859940656201752) (lf 9002920932959310135346) (lf 51129237069845)) (node (lf 12685090977) (lf 837769590141796392) (lf 12685090977) (lf 12685090977)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 8707809033486695284744) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1335431) (lf 139104664527037) (lf 6936714439023520940044) (lf 1335431)) (node (lf 121506572181645) (lf 1116999920441557020) (lf 8560280143281303289912) (lf 121506572181645)) (node (lf 127008023109831) (lf 981901273039798312) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 1004417077253636134) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3293461) (lf 909808493555744788) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 10939531340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 16107044960) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1099000916973879352) (lf 16846250187) (lf 16846250187))) (node (node (lf 114909770817673) (lf 3162443) (lf 936838887815643172) (lf 114909770817673)) (node (lf 1369155862660497424) (lf 963849490866470928) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 7852499029) (lf 963886874932985940) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011731837136) (lf 1062977070374420584) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1253401) (lf 3391869) (lf 936849882931986480) (lf 1253401)) (node (lf 12416639129) (lf 116558702215196) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605909) (lf 1004411577950584844) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440393833) (lf 891787497708060680) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 974943) (lf 1062926485121531916) (lf 2483200005)) (node (lf 188431) (lf 13087014952) (lf 9003056046445689634876) (lf 188431)) (node (lf 50033081294923) (lf 113261375242286) (lf 50033081294923) (lf 50033081294923)) (node (lf 1099008067021611172) (lf 1044928579018416170) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 42333143965709) (lf 3227941) (lf 8117396136133673811988) (lf 42333143965709)) (node (lf 57727649128487) (lf 981902372551442467) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412305) (lf 7896161326730020814902) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1004417079401119814) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 3359063) (lf 8560199067492894195748) (lf 12013707411)) (node (lf 12685041813) (lf 702645111196188696) (lf 12685041813) (lf 12685041813)) (node (lf 65426781003847) (lf 127558314950719) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 7748263089678137262088) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876937) (lf 89619861667856) (lf 1062960569982206000) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105180088500219139439820828) (lf 747678908379611156) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712114361) (lf 9002812823478508863496) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9597689991) (lf 8658067553) (lf 8560199054298754662412) (lf 9597689991)) (node (lf 1318945) (lf 13825761358) (lf 8707854105766852788298) (lf 1318945)) (node (lf 1053962173196812426) (lf 12482871354) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 122610311200816) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723147) (lf 3244337) (lf 8117477200926966628372) (lf 5301723147)) (node (lf 1400875) (lf 138551552344160) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 113256140750924) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194319) (lf 1004423676739420234) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046451145187332) (lf 3514795) (lf 7305739406784581795878) (lf 10182981046451145187332)) (node (lf 1098981675520901284) (lf 138548666662936) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16644751572) (lf 891787499385962504) (lf 16644751572) (lf 16644751572)) (node (lf 16712114419) (lf 8707529810309797806088) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361547) (lf 878287699444989976) (lf 8117396152626348228658) (lf 10537361547)) (node (lf 1548475) (lf 13825065000) (lf 1548475) (lf 1548475)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 16846315739) (lf 7674737322161552801800) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2751537157) (lf 3293443) (lf 9002749779680795328532) (lf 2751537157)) (node (lf 417827) (lf 878304193596047406) (lf 417827) (lf 417827)) (node (lf 7315496973) (lf 136353267253326) (lf 7315496973) (lf 7315496973)) (node (lf 1117024664621465828) (lf 1062972119552196658) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 26939175854089) (lf 3178813) (lf 9003074038853966594068) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 1116971880478474256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410819158163) (lf 131948912312396) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129454063665) (lf 1099000918584492112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910023) (lf 3457393) (lf 9002812842170206535722) (lf 1677910023)) (node (lf 100617327796375) (lf 981868288093667352) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 666609717040283660) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147447) (lf 7674593206973476683784) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 1080971123154092056) (lf 9002956961756329164850) (lf 51131384569877)) (node (lf 140750106329248) (lf 100062001020968) (lf 140750106329248) (lf 140750106329248)) (node (lf 1925349) (lf 1004413778584485924) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 9003001974662858768392) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 90119) (lf 139105067245789) (lf 666609713886167052) (lf 90119)) (node (lf 85837127663781805736280076) (lf 10940022812) (lf 9003056040948131495986) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1116994970222805032) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 990882084351082532) (lf 1990887) (lf 1990887))) (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 6567806583544469602324) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 61028331806791) (lf 131955623329876) (lf 61028331806791) (lf 61028331806791)) (node (lf 136355549880548) (lf 1004413779926663224) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 82209907356971112272592904) (lf 3227973) (lf 7674593222366639472676) (lf 82209907356971112272592904)) (node (lf 96218677297294) (lf 9664299024) (lf 96218677297294) (lf 96218677297294)) (node (lf 8043744303020015894674) (lf 1135043453861691468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279994892218925104) (lf 1062964968028889170) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5838921751) (lf 3228021) (lf 8707755008982864412714) (lf 5838921751)) (node (lf 1107986675685179542) (lf 85767007567900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675210) (lf 1004393985764278284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130803) (lf 6789167505832317108232) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 8560036924712169029644) (lf 1335443)) (node (lf 8117414157133615939732) (lf 95668450738216) (lf 8707755018878469062716) (lf 8117414157133615939732)) (node (lf 1035945575395639430) (lf 119853210615848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 1044957720237375526) (lf 893029) (lf 893029))) (node (node (lf 10403029131) (lf 3375389) (lf 1062930883168043028) (lf 10403029131)) (node (lf 819750800901554310) (lf 138551552344140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092566125297806) (lf 138555109113976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722712141) (lf 1004418178241675324) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 936836693155233928) (lf 3342667) (lf 8707664933691781955620) (lf 936836693155233928)) (node (lf 12550856883) (lf 7896134284241535614992) (lf 12550856883) (lf 12550856883)) (node (lf 16443416787) (lf 9298140915524447191126) (lf 16443416787) (lf 16443416787)) (node (lf 7852679219) (lf 5460866824533992112136) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345598996) (lf 3408255) (lf 1044938474622779440) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 136349911810076) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767885) (lf 1004418175020449804) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872528070710259417144) (lf 1044909887320358920) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 11074084997) (lf 2105567) (lf 8117396131735627300876) (lf 11074084997)) (node (lf 1319067) (lf 138551552344104) (lf 8560280150977884684358) (lf 1319067)) (node (lf 58829979639883) (lf 136351119769646) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927751) (lf 1099000916034355242) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 3211559) (lf 7748479269057321205780) (lf 86321394720907)) (node (lf 26940786647049) (lf 1117010368419266646) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 1080966172667117626) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554573168868) (lf 1044943972181205062) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14161240211) (lf 3440987) (lf 9003074047650059616292) (lf 14161240211)) (node (lf 12685090981) (lf 1080947480969150488) (lf 12685090981) (lf 12685090981)) (node (lf 16577650899) (lf 738665112055087112) (lf 16577650899) (lf 16577650899)) (node (lf 68727597867123) (lf 6124985639985762959368) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416393353) (lf 878301992559493136) (lf 1098992666072973360) (lf 12416393353)) (node (lf 138001394393259) (lf 963856088607408156) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053717661) (lf 1004400583371014164) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 8560117987306438590472) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13355835527) (lf 17249050865) (lf 8707800028486463782924) (lf 13355835527)) (node (lf 6509830169) (lf 14631329882) (lf 8560280156475442823248) (lf 6509830169)) (node (lf 7315497035) (lf 138550948364346) (lf 7315497035) (lf 7315497035)) (node (lf 62129454243881) (lf 134148203995184) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731956871) (lf 3326259) (lf 8560226080294565445652) (lf 9731956871)) (node (lf 129205167055019) (lf 684626314640162832) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227757764691) (lf 1080980466318344268) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 1098989367538212938) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657349) (lf 3309923) (lf 7674692302657953431590) (lf 86321931657349)) (node (lf 1499191) (lf 83569326784536) (lf 1499191) (lf 1499191)) (node (lf 16644735128) (lf 1004417075240370184) (lf 16644735128) (lf 16644735128)) (node (lf 16980582645) (lf 6789140484234552836104) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 13087473688) (lf 8707709977384637136946) (lf 12550627467)) (node (lf 1548445) (lf 16107044904) (lf 1548445) (lf 1548445)) (node (lf 12986944728738600452128) (lf 1044957719029415956) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9298289549712696230074) (lf 8560199052099731406856) (lf 9298289549712696230074) (lf 9298289549712696230074))))) (node (node (node (node (lf 1106053) (lf 139105067049149) (lf 8117234002149041668108) (lf 1106053)) (node (lf 121506572230797) (lf 878304192388087836) (lf 8560181064089500958776) (lf 121506572230797)) (node (lf 696325) (lf 119852807847976) (lf 696325) (lf 696325)) (node (lf 1925315) (lf 1062939679261450276) (lf 1925315) (lf 1925315))) (node (node (lf 684626317392527492) (lf 3375377) (lf 7748398204264028389396) (lf 684626317392527492)) (node (lf 1315106069256880132) (lf 1135014320695902262) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 131955757547606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 1004423675531460664) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907429036952849055752) (lf 3162439) (lf 9002758795676143108132) (lf 82209907429036952849055752)) (node (lf 1071952929991475342) (lf 119856431841296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 963883576398102606) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1044956066809110620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429659287) (lf 3252619) (lf 9003056036550084984874) (lf 14429659287)) (node (lf 66524279136297) (lf 1116978477548240924) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 801717705861644300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880279) (lf 7674611221371986198536) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 1056887) (lf 828739301008605196) (lf 872488965)) (node (lf 270363) (lf 107214866432040) (lf 8560199080687033729084) (lf 270363)) (node (lf 581641) (lf 138546787385384) (lf 581641) (lf 581641)) (node (lf 827429) (lf 1099000915765919782) (lf 827429) (lf 827429))) (node (node (lf 13624270987) (lf 3522845) (lf 7674647256766074994708) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 113262784675918) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465229) (lf 9150539919346505515054) (lf 5436465229) (lf 5436465229)) (node (lf 13429788193594314408036) (lf 1044938474623066172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812111379) (lf 3457359) (lf 8560118002699601379364) (lf 1812111379)) (node (lf 16308986035) (lf 963849491537641488) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319253) (lf 1117012562409160794) (lf 134704470319253) (lf 134704470319253)) (node (lf 7718199347) (lf 630578717843881992) (lf 7718199347) (lf 7718199347))) (node (node (lf 84122774184073) (lf 107212852977692) (lf 936857579513495600) (lf 84122774184073)) (node (lf 33539064487963) (lf 8855256896282189807644) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555702301) (lf 1044957718492545036) (lf 53332555702301) (lf 53332555702301)) (node (lf 16712130793) (lf 7305712368694143107080) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 738671712145571973) (lf 2023663) (lf 8707709956493916209164) (lf 738671712145571973)) (node (lf 1269911) (lf 12215148598) (lf 9003074066341757288518) (lf 1269911)) (node (lf 12175328519691929477130) (lf 113261912113206) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16040927463) (lf 122608834625584) (lf 16040927463) (lf 16040927463))) (node (node (lf 79174300680324) (lf 3424553) (lf 7453376399873705295892) (lf 79174300680324)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223377) (lf 981886979791339578) (lf 6510223377) (lf 6510223377)) (node (lf 7584211023) (lf 1098987168514957382) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496403) (lf 3277149) (lf 828753594659766310) (lf 15944596496403)) (node (lf 16443187365) (lf 10201169944) (lf 16443187365) (lf 16443187365)) (node (lf 135804116164807) (lf 74773166424072) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 6936642379230459625480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378251) (lf 981891930814890000) (lf 1098993765584617520) (lf 1946378251)) (node (lf 1126003273486450858) (lf 1134992876326617116) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138553297944732) (lf 891794096455729172) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615707) (lf 7453331357280361742344) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 7305658333200028598407) (lf 2105585) (lf 8707854071681992327180) (lf 7305658333200028598407)) (node (lf 1319069) (lf 16107462768) (lf 9003002015344788996178) (lf 1319069)) (node (lf 59928551710733) (lf 14630469708) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121098345) (lf 909824987639660594) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892706443) (lf 3522871) (lf 8560235087493820203028) (lf 13892706443)) (node (lf 1053944578863022218) (lf 837748699420753936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078758055954) (lf 117654187327564) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 62129856946225) (lf 990906273606893648) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295441557) (lf 3244397) (lf 9002902911963730853926) (lf 14295441557)) (node (lf 93696104730989123407855654) (lf 927825092565123096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 1004423672310235144) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549845) (lf 8117306057544056471560) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 89620398833688) (lf 8707755013380910923826) (lf 1286173)) (node (lf 516155) (lf 954858784151683112) (lf 516155) (lf 516155)) (node (lf 876645) (lf 1099000914557960212) (lf 876645) (lf 876645)) (node (lf 68727732019261) (lf 8560226073697495678984) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 6125057699778824273932) (lf 1597573)) (node (lf 121506840682637) (lf 981891931620196380) (lf 8707773031077955321912) (lf 121506840682637)) (node (lf 6912925767) (lf 113256140750888) (lf 6912925767) (lf 6912925767)) (node (lf 1597603) (lf 909818390569893926) (lf 1597603) (lf 1597603))) (node (node (lf 83572548509828) (lf 3178773) (lf 801722100888240148) (lf 83572548509828)) (node (lf 30239724216359) (lf 1116999922454822970) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 131956025983066) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 1062950674377728056) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 3342663) (lf 846766893926055972) (lf 88520417976457)) (node (lf 62125695639569) (lf 138548129792016) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433491) (lf 1117005965339394126) (lf 7852433491) (lf 7852433491)) (node (lf 9445818464107210014928) (lf 1098999263142862940) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642887) (lf 3506553) (lf 1062947375842476080) (lf 14429642887)) (node (lf 1515703) (lf 102265050841116) (lf 1515703) (lf 1515703)) (node (lf 68725987057755) (lf 846753702135431180) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577650871) (lf 801715503818473480) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 1007727) (lf 936825693676109836) (lf 1409392645)) (node (lf 221207) (lf 117660831105064) (lf 8117513251714218213436) (lf 221207)) (node (lf 860169) (lf 100067235512366) (lf 860169) (lf 860169)) (node (lf 16443613413) (lf 936842187357421610) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3522847) (lf 9002812830075578630164) (lf 1155085)) (node (lf 57727112241189) (lf 1135020368882270286) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 954863182198439990) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314358860) (lf 909835982755938374) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570453523) (lf 3277139) (lf 8707709969688055742500) (lf 5570453523)) (node (lf 12416606357) (lf 6862891440528599253016) (lf 12416606357) (lf 12416606357)) (node (lf 134705007206549) (lf 1135039055815114848) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 7305541231908302716936) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393367) (lf 734170311808974864) (lf 936859778536783920) (lf 12416393367)) (node (lf 67623924949019) (lf 981870486714155036) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718556701) (lf 1099000914021089292) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018101) (lf 8117369107938839773192) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4764803079) (lf 2105473) (lf 9002902897670079692812) (lf 4764803079)) (node (lf 1826967) (lf 622627) (lf 9002947967751213940810) (lf 1826967)) (node (lf 1053962173398212802) (lf 131953610063926) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 115455096930352) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3326251) (lf 8560181044298291658772) (lf 1171471)) (node (lf 57728185999369) (lf 131954482479200) (lf 57728185999369) (lf 57728185999369)) (node (lf 16107839694) (lf 9298276008120105762874) (lf 16107839694) (lf 16107839694)) (node (lf 7449731119) (lf 945866978798223434) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046451145187346) (lf 3440993) (lf 1044926379994775590) (lf 10182981046451145187346)) (node (lf 16443220117) (lf 10201333784) (lf 16443220117) (lf 16443220117)) (node (lf 14430150809) (lf 1004403881100640264) (lf 14430150809) (lf 14430150809)) (node (lf 13724936103172250566740) (lf 7748299118475156291592) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107127819) (lf 1080971122617221136) (lf 1062977062656868400) (lf 6107127819)) (node (lf 1548349) (lf 12214255656) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 936830092729516052) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 8560136001704948105224) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1677795335) (lf 3219847) (lf 6125057704176870785044) (lf 1677795335)) (node (lf 303139) (lf 16912769148) (lf 9003074085033454960744) (lf 303139)) (node (lf 59928820162573) (lf 16912449612) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 1004418177570586674) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600842263877932630150) (lf 3440955) (lf 9003001981259928535060) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 981863889644093456) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410953392339) (lf 1080983764853276748) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926084186161) (lf 1062963868517261392) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 8707908129171172032550) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 8043744270026546003992) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1062972116733624328) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147507) (lf 747672308155727880) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537319477269) (lf 963877532842246168) (lf 8560226096787239862322) (lf 33537319477269)) (node (lf 17248526521) (lf 100060658843688) (lf 17248526521) (lf 17248526521)) (node (lf 942187) (lf 891802892548751396) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 9002956938666584981512) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1597575) (lf 139104664395965) (lf 8560027917512914272268) (lf 1597575)) (node (lf 121508719730837) (lf 1135014318951071772) (lf 8707854095871248138296) (lf 121508719730837)) (node (lf 118211393151111) (lf 116554675683368) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 945847187588923430) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3326229) (lf 936830091722620948) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 13087014988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 16643981408) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 891816086688284732) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3195211) (lf 990882084149395492) (lf 720655664502898824)) (node (lf 1369155862660448272) (lf 981863889644388368) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6241820693) (lf 981901273442500692) (lf 6241820693) (lf 6241820693)) (node (lf 1153054011731804368) (lf 1099005860212703327) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13745439023113) (lf 3416479) (lf 990893079265738800) (lf 13745439023113)) (node (lf 16711622839) (lf 117658213859356) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 909804096918732812) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 909801896485978120) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 172037) (lf 115457138689183988937637950) (lf 1098955282677366796) (lf 172037)) (node (lf 516119) (lf 131952334995496) (lf 7674755370644922777670) (lf 516119)) (node (lf 58829174317131) (lf 116559910174766) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 3260709) (lf 8560117993903508357140) (lf 9887580933094851559428)) (node (lf 31338833174537) (lf 981902379597906006) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 963870382258569270) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399416036) (lf 945864779774967878) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 3424599) (lf 8560226089090658467876) (lf 14161191059)) (node (lf 16443220147) (lf 9297861658262689251352) (lf 16443220147) (lf 16443220147)) (node (lf 47834326425623) (lf 630578720997998600) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 8117197971152999383048) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416393365) (lf 107212047712272) (lf 945870276460675120) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 8043735265026314502172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 105181121517887267174711324) (lf 1004393986301149204) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249018089) (lf 7305739390291907379208) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 10134560903) (lf 8658034801) (lf 8707773006888699510796) (lf 10134560903)) (node (lf 2214830105) (lf 13826023502) (lf 8707908148962381332554) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 113262180548666) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 127550328922160) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239495) (lf 3162419) (lf 8560199058696801173524) (lf 3154239495)) (node (lf 32438747488267) (lf 1117024662070427760) (lf 32438747488267) (lf 32438747488267)) (node (lf 131955422773392) (lf 1135020364117164108) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194287) (lf 1044946171204460618) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657363) (lf 3539297) (lf 7674674288259443916838) (lf 86321931657363)) (node (lf 1098981675520901268) (lf 7895990173451506008088) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14363033752) (lf 1004411577682149384) (lf 14363033752) (lf 14363033752)) (node (lf 139104664576213) (lf 9002677715489687502856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550643867) (lf 89620398538776) (lf 8560118010396182773810) (lf 12550643867)) (node (lf 12685107357) (lf 14227767336) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 990873288056496148) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 8117459179931387346952) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 747678905225494548) (lf 22541666230281)) (node (lf 1351843) (lf 1116999921649516590) (lf 1351843) (lf 1351843)) (node (lf 59929625468941) (lf 138552290541646) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664621465828) (lf 1099000916571226162) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 26939175837705) (lf 3350935) (lf 747687701318516772) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 1134986279256391696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 136347495694412) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 990907373118521426) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691192343) (lf 3482023) (lf 8560118005998136262698) (lf 3691192343)) (node (lf 135801968418983) (lf 9298140881439586730008) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1004384090159480844) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986896983) (lf 8117315064743311228936) (lf 7986896983) (lf 7986896983))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 8560280139982768406578) (lf 51131384569869)) (node (lf 17181409440) (lf 1080963973643681832) (lf 17181409440) (lf 17181409440)) (node (lf 1990885) (lf 936838888822538276) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658288700) (lf 8707908112678497615880) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))))
set_option maxRecDepth 524288 in
private def p37990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c101933327594f4600b860101a94f3e304801f05554f363c693cb831a0e129e4d0a3234a07e481c4509880e14229e3c0e925714f1613f8655268a003c15653c383a208129e0c1e901ca096a9dfc6310d054ef643085ab275a098c4af8205115f240445753bb84e207229dcc7db079d17b62eb85eca76f17842ae53b58caa1a0a9d9c6db0db218629d8c18d07011e862eb88610bd21e849d7c957132726544c953ad8bae098c2d585e8a7533f5c7a081f91eb53c9e9d493ad03fa07fc79353ad9eb207e479f53ab8caa19fa9d4cf4f1e6a07ec7ea506188ce11f4830526fa1ee146493745098e8214229d3cdef0a323c328e7d0a90a32473a284c1490a114e96304801f05594e8e123824f03914e86023806101194e7e347809d0bf20b844b488d791fe235a9cec24d04ae07229cdc13f0a154e6600b801f01194e5e9c79392a72b17842b0539380c20ab29c8c5df0bc214129c7c65d0cb22152191c27d06454e3613581c8a717101c09f8508a7131f6c1e8530b90ce4c2a9c3c86907f94e162038508a70701140de8092a703100c3298424a6ff0a0432a82a8a6fb09cc1f483fca6f7036417f53798fb60f4a9bbc1df04514dd635080b505dd4dce13783f8a6e30c249b7c6e70dc618629b6d36d26de119c837536f88ca4db682f847920b534166828f99020240ba682c103020a3cca67bccf71a0a165c67e536b90b61ffa43fc69110fe4d9a9b4c03b26c94d9e13d80a305c54d96313841091a311f4313868f04f6027401d82e311a21042485c95112154d8e099803d0a364b349b0d2c302b122764a8889ca5270e4c3a948d988f607ec969930711a7243444fc8ff113d232630286070fcd224e2fe85ff0fcd1e0632f929285fb18c432a932e8307134c13488630bae1b441f980d90756254c4ac89a512fe22c446c89a3112625f417e82ff02160434381870505ba191402a809d005e1a3c30e82e311aa234c4a8898f10fa258c464800d0bf20a7c0c18781048a20fc0e587c907a50bf636883f3062a036417e535f81d204929aec3eb26b721a41ff53598bae218c26985eaa6af09d41ff535588ea040459053538c4a1fdc35a53518c521a3c13d809d051e0b8495488b8a69f237c44b534da65e219442a534b8806178c2f08428a6931ec43e08854a68f028c17048df9332237a094cc710d563282091c1290496048a482c1490a190dc61f883709107220c48253458c6a03529a1c37525254d0631a933f8096035299ec0ab08b14cee2f086c70056076c12d5339934a236299bd079056a41fa99ac5d70bd6080c999c9552663267c454532f8fae1f5430c532d97321664637532b84ea03a40934293a23a454c15a8fa081ab09fc14940d181a2004406a42ab85020aaa994c0ab08b54a4e1409292a64f471423391b6a64b21b41cf8400a64718cc3dd867ea64308e4085531f83a615ca98ec6d106261c12253c5e301ea129a98dc0ab08b94c663ee84fb0b154c5e23c847b20cd4c56831847d24d14c4e31886970d81256e4ae895aa62309d4093530f80924ac4015530d8fa607641dd530b8db22152984c5df0fca2152116c0e904ea047a115c22b048e08b2975c5f925d61ad2983c5230262056a146c62305194c160f1802a933722ec441c99b11054c0e36f871ca60307bc2e852ff84ee22e414652fd8fb6215297dc22101a54be64b788bca5ef24f44d288a0a5eb1fd423f86b4a5e7208436152f185920a2a977c6010bf61092976c5f925d725b44cc8960851f09dc01c828ea5d3087c2e852e78d1a1ac2972c277051d4b8e34786b0a5c31ad496fc90712df263c4b752dd822e032a96cc7f70ea9234696c88d090f721ec4c48754a5b71e5c0cc8384923b247496cc99912054b5e48e899911714b560dc81af04b54b4e315803f0a461042968c70f0e122152967c51b0266056a966c62d051d4b2e13182450bd222c44d28952a5931c94963c13309e54b160ad92c3917e226e4bb889a8f6b24744cc88848f571eac3da8854a58306043bd92bf83561e9c95ec8a512ba265a95dc6dd0e394ae636f830ca56f0fc40bf877d06e61e9c95ac8e9134a264204bc7d90b15025604b800f0129433633e87bf8f5e1c863df88548d6f101486646b38caa0de403482ac8bdf1adc2f786b28e371c6c4228720a19b1a8405a845aa1734ad4866834f21714ad61aa834721814ace1aa833b216d4ac609d813904b5129e37484a6905b178c37484aa905720ac420882ca55f06341cc81c8a55b178c2534915919a254448a4925924a2342955c83f0e0a268c4d28978921f266448e487390e6243a954c99911a125ae0c7825a926f21ec49b487790ee25aa471c87b11c5244643b891090ff113443f88d4a54f1ad4952c91d124b26644b648c79336231a43fc87f12494a8e42f87a2918b266446252a191c2263c469529f92b24a764bf88928d8f064c0cb802a8d871b1c2fe86c2a53706540c8802aa533062c0c4802aa52f1f640f0858aa52b1c74318871ea52701b4156529187be4a3e13783fea51b1bf437c9220a51709241278228a513211c4228403080a12aa90bc46908fa485a918c40508d211f4918528784960944114428b84ee0a2a942c84103be0f42941c4650ad62a6a93fd27f2503130c26684b719b949fe93e8cfd099e2c8a93ec4c1098a12bc594527b908e49e6032806904b5) (ReplayFast.packedGroup 6 0x4d6aa51c67301062252a50c5ed035b4fac0d6549f90862124414549d81861ad4a4dc88d12e952663c78854a92f10f4a4ac6d70919524e3ef83d129231cec42a548f84de22ee43783fe90ef21dc45d548d908a0c32a45c03b018552263f183d2a90f246421c548587b21b52a41d29d12b2179aa40c5b110ba17aa99cc86927b9267e4ac897d253a254c99c831701b21b4498e899f058604320c1c315030551fe42583d2a8fb0744a3dc7d1077951e634c82ea92d717844b5547790de1c7aa3ac66327c551ce48d8958a8e3059c0af802aa8df170c2ae546d927e150a383c081021908e606b82390e0d51ae4ad85e4a8d309a404094678bda4fac0d5540590c650149ac5465860e0c3437182eea8c7228c448546183a2081c99889550bcd517e040810f28bb4a7c2f6545b84aa0722a2cc7d3087a15caa2bc0e3091d51563f2858ea8a710543c281870a851b563e881d107de16c442e82630bae254c4aa88f3266226241de83bb040a081c40087ff25fe02743478727026202f4358896d2552237c4b082e106461e0c36a8964a8a3237c4b083230f061b344b2544f80920332a26c801134322bc4d0544b8fa60ef2a24c1d90ae5511e0c68386a88b01841555443a80a17aaa20c655055550fe0e38094a87b06040d5543b83c21632a1cc6cf091950de32f8426a86b1f3c2b9542d84c650b2a19c26b02d60892a18c1eb0fca1632383c3bd05ba0c2a380c70710621c02a17c0e9061550b69ac942ba666081aa14c0e92821509e00c82eea84b18cc341542388ea40e2a10c043283f02ac069541d840e4ccc2f5541b8fb21632a0cc23d0349505ea0985eca82b4fdc048541392b62602a08c6df0615503e374830aa81b19549c9540b8ca61a0a44ac10d112a1c12a04c9371211501e3e78570a80b2004a01c98912a9500694f810ca7ff0b0c89053fd921622d29fdc8d7116d4fe61378400a7ef017402f825aa7d321f445a53c18c6219fa9cfc2730801260e1228968912b22544c153978dba12a29bdc01901194da636e8716a6c71f3c4c7534781b6043299ac85d263f16c49fa531792fa1c0a98ac6df06114c2e1de930791f6257a97fc7ff0c4a2002454c26311514bd631592fea5e309ec9cf52cb8bae4b2a966c28127d14ade1409396a567098c99a45e990c217a24d6c62525e926ae1c892b693534c5c98a49a78bbe4f024d2c47d26d11f5e3eb930a90ff028c43f499f87e64dea17ec28105f9267613b936291b300fc46c49998d224d1a4cac86f0e39263e2ec931e92ff00f4966495d8c5a4b92146c2770519254601f93069203188c97848ff86a64aca171c27b05c50b8613d82e08bd7175c2f5437387e20dca14fc279053d0a7613c829c85ff0fcc17f436f87e20dba1b6c3f106d90a2613b8288864b09f419245738bb215ca246c5dd091922ce48088b291f7240447d48ef920223ba46dc90111b522564808894848b257412248ad92ba22b2452c95d1149003647f800c918723fc461488d91fe2232473c8ff11cd21f64a8887c91172544445493992a224e24bec97f12f924be4bf892e923725fc48d493f932a24fa48cc995123126264cf899c928b267c4a24929933e24a247ac99f11e925964d28964910326944404943934a250a49ec9a5127924ae4d2892a91e7269447948e9934a23a24bbc9771311253e4bb894e91e325dc478494d931e2532490c98f124123764c788dc910f263c443496193322582438c99910e124c64cc8930907f26b441f49a3934e20fa4b4c9ab107d259e4d4883e92cb268c41f45f992ca17e24b1c9630bf125864b085f8916f25a42fc48b592ce17e2122c8b5048922ce45b8244916322cc122488191620912006c881001921f643e800c90f321e4006487590ea0032438c87100190efe1f783be87730fbc1dc43bb87de0eea1dec3ef077915d62ec85748ae317642b845418bb615022a1c5db0a85123e2ee848ea7eb175c2f445e58bae17922f3c5d70bcd4f5e2ef93d6812f177c04b539385024e4a9cdc40727354df61d1937ca687197c9a1535984d24d629b3c69126cd4d7e13a935ea67b101499e49058e82241298dc40526354fce314828ea5df018c977530d87de4c32994c40526514c662ef9318a52f171494b44ab8bc612aa174c28305d10bb614182ec85d70a0c17545878bbe161a22fc40508bd1166202845888af101422b44a58bc61292251c5e3094512a62f184a88a0b101c28242ad85020ab2154c28105510abe14082ae85df0a0c177450d880e1432283c4070a0d0a9e14082a6884f100c21345538bc2154a198c28506610bc614182f0884b100c212442188061082211c4030845116e202845a88bb101422e450b880e142a2c7c5df0b1d162e2ef858a8b13177c2c4458d8bbe1632214c40308514f361d093cca74b18e499f5391880e4e429bac28326e9185e30b93a4a6bb09bc9ae46b385021aca9f8c13106464d3c0ad53ef824e019415548a98bae17a44aa899f11520fbc0e892cb040e035c05b811ea7db069c9f5c9571147265445153e9854e0ab432c830aa7cf096442a53e5860e03c4074808c919f265446748eb932a23aa9f1c6df0e314f861388126a7bf242c4c553dd84e60ffa9edc89d13154f6635c86bb0c314f5e0f48096860b2154182825a885301b432f8428a7ab03c4076802aa7a716ac131885724f6)) (q (ReplayFast.packedGroup 6 0x2e465c88bd3179130266048ccd17a70e4c6034bb197a6341c66b85af11510df61eb826706420df412d81cb0bda254c4aa88f326620ee46648bb10b5e081a194d29b00560ca41c25527861a21141ff83dd28c9548611780a9050603a413a952107fe2104422830d0c2e549c995804300c24e4c015860505de078c19683d0aa4f09d4a9083ff10da547ca83c4ad2a0d548611780a901d20f74a3282ef0c0a5466156800f01a5541e65382670bda255c4758cc318b54c3e0548283261d52ee05480d2825304a464e547ba5325462a35c26303a61664a15d42b27e951261c88c00a6172d3459a8b5d03a2098ca4087d12615330e1c8817f0efa0dca117c27501d208b4a90935f2a3e54b44218845108e21b4437830d045e330c1fc83dd193e4dd43428061050651ac17786050c1e0ab4a3d824f070a0ca4015808b289151ee12d81992a0e135aa35c061002202c412d809309ae06343c084aaa8931b0c5ab8c9d17ca0e4c09486712441330e117952d10da21bc0748845061a215c661537785060b94a5d83d099870e5c1d18295198533564c881d107b21f44a244cc3993e2d5c66a8c2b19864cb633a89aaa4bb26ac62a4cd598aa19bc4d547a18e961e82633c1990aa52cfe2cb8b3e9867099c0d54c078ef61e8a600c17f2a492cde30282ee85474db4234847d24b9050e0a3814304b508be11680e92a5a2114186806110de21b4420885704ea54849af951f18024ddc1f383dd07ee4dd411784d70956197c2ab8426845f4dd41eb868501d20c3403082dd095a54c41518c67265a1644117946b11f108be256868518ce01c46198c07045e098c59b947b167d30ce256868518ce01c41338c06980b3014619947d1719301e25685eb12ae246426b84ab0826109c27b92db0b1e0c840e583b919aa301ca258cd299ab17ac4ab891919aa54a4a938b870ce210e2a94cc050cea10e2a93c5eb12b225f43559443106e19bc37f4cd598123354a25c67308714cb62c3919f89ee1592633c5cf2a6654a46338cd1a65a16b42d785951799319e13386c30bd6254c4798c67170e0e4c90f921d233e1bd46394c6798ce549c9b64c6799a2326c6338ba903a6512a668c6ab19a2318c5d281d1077954ce361953f169e54cc5ae86ab16b154ce8e99273243e0b4c5a05531a6ea1e04a9b55298d8654a463a5377980208b4074952d108a0c34030886f108e210442b82752a4201c49af84ad2a3e0fe41c583a3072e4e4c302937704ce54e42f589571146537ca9a95332a7a54c2a9ac5cf2a69537ea6f81eb04b605e40d554dfa6ea0bbc01080b1134e537c2c7553581d20c349c986050f020184a9a553981d20c349c986050f0201842c89535aa7654e29bbc0e9061a4e4c30295350b224ddca9fd53f0b5a16c459c553f96d216bc59f553b81d20b94a9f825b07a2050419b83392a82066aa9ac0e9061a4e4c30287810d86018414a84ad2a720b94a9e953f04b60f440a08339033654d40bc953aaa6b54d40a695418a9214e2a9fc1eb08ba54daa9ec1df2a6554ee1c585cf03d60f4419085e512ae23ac1b68b4aaa6b024c0229534aa734dd4a9bc4ab09ad54d680790f508fa2d3aa99c17304454dde11493772a6307741774c01845a54b4436827501d25484600937507ba0fe41d1856698034d7c11680e92a5a2114186806110de21b442382752a420a0c2ae84d70ace063c25592890746022c12d878125b602c4194802a970f304c600947d170d54be2d685af0b4e2f0aa96c27501d208b4a9083ff08020f741d183972a5a0c3403093930c0a0bbc0088092aa53328c5d385af2a52329aa96c0e906025194a95c0110032024aa94d36d0d56549e234925caa4b2184a33c26728cd33463e887cf19a1548e3558c74aa430c2c18388450dce10041cb9392aa2f21bca5983dd05de18142fe86992a2d547e1f4935aaa3b0e5c966951b801e0064069551987460722a8bc68327c554560ef825aaa27077c1e9551190821f7c3f192950c31529604094a4a97b0bb437094bcaa1f1ba407a84a8a9b7061ca6d550d8152542e34c82eca89323cc1de53178fa65122456c8ad040d1a1e2dc86ab10b6098c2639481262e510a342c6850bf61a1aa84c0db04c212f4a40929f0215541e21384aaaa0b03c4150830caa0709a4a2ed45d0219540602180caa9ff136ca6ec6e929b953f604081aaa9f703d426d54f98d3e0bbaa7bc4e1238953d611b83bca9e7098c2639480a9e3229447654ef915a0812a76c6ab289953ae022808e832306441c054e9925e2562a73c5a904ce500aa72c31717d1500e9fa94030ffd538e477883ea8872174a2154e1880e10142c454df89ee066aa6ec0f50619536e3c28370a9b3129c9ba940ea8db51b449654d783ca096aa6ac841108a1634a69c251255922b645688f8a89b07443e8944d040d4c5e4ac8837262d534603f9400a99f0fbc4798881077605e41908384a99b09442c654cb919e0b6aa07c0f5281d532606094c7911a243246ac87d11a9531602293f70055530e9fb808ca983500c9fa54bf84a2049aa5ec6a1255906b61318153035a4eb2a5dc141005525164a28954a9731b74a3b54b7927a254c2f654b58c6a1a0aa59c86f26ad52c6064933aa95f05f40bd8323295b238c43c54a983a252a2a55c1db03ba00aaa54c3d928f5529e2928566a94b05fc0d5535b84ea) (q (ReplayFast.packedGroup 6 0x7443e883ba970f165421e84b124a12cde13484cf0bd924a63c2818706e522b61869465108a4a421bec3d918c508be13a80e9045e0df41858307108a0ffc20083e72a3922a62d8885d02fe22a2452c5b1040d20de0c0877b0a810df61be820104ea12045d5951f02510df613a84811756080464e820104ea12045d580e9045e02a4a93830105ba0a0ca8f837d074610041fc8843108e0f5c1f383dd193e0bbc30285fd0c1e1a64452933f275620dc4949505170e300c1b68c2e86fb080413a8481193e08045f2822f04ea02a40749527115a2cdc42d837d072e080414a867124b90db63e883ef10b62e2c5fe8c1728fa1df41b6437d840209d42408bab01d208bc0549527050602dc20083f910860f9c1ee8c9f05de18142fe860f114a4cfc9d58bb11716300c12f837d0b7230425d8c39317092cde100951f194122b61008b5686db23d42ee88ac840309d4240836d04020e8c5a0827504020e8c240836d2a3e2cdc5d88bf716b92fd621791b097a70c843a28362976308041d1827509022eac1b68b58966f08041d1827509020db45d58b59166e07bc13a80e9045e02a4a938201072e1e041d1848106da2eaca8f8bd30d862ec43388b5a97a71954a8c4bb183de02a45d8811917a2034c148933e976349aca8784bb16a12cde1008397074609d4240836d175603a411780a92a4e547c5d88b3707fe0f9c59a4b3787ee2d7413a8b35108e210405480e901921b0c59b8bd303be0bbc5ad85fd267e4eac5fa8b5917ef1aac5a74bf597a219c45ac4bd1a3ae3ffc1639142976308041d1827509020db45a0420184ea12041b680e9045e02a4a9382dd050602dca8f840107f2210c42383d707ce0f7417786050c1e229499584ad04024c2c4948b8324f6072c007885728f605340b793d3256616c46124201845e0a0c054827501d2549c200884307f20f7417786050c1e229499584ad09022eac2fe93ab267e0f9c1eb884710ae0db418082dd016e547c5c2930b1252003ca82927b28f6072c0a68bb104c6080499985ec97632e9c1c78b94975b0b2c8904b87970e2e125c8c5b106f924a698792af055922b636789a2914b010c0308329272520de1ee937507ce09d4074822f0152549c18084ab01a61e0402492ae89030e94436840086fb0f64a26436d97622eb45d588ad106e0df442e826704ea03a411780a92a4e0c0414a80b719462e9c2d888a507ba0ffc1fc8841072e1e0462c817f18ea16c4a7984c712ae25544758929090210ec255836d18fa0c8421e83d103d63262452cb9111492ec65d68bab106e0df413a80e9045e02a4a93951f01920f9c9b986c307fe0e5c4208847166e2f4c0ef820f05de17f49d58c750b5a474c9398ffb05aa2fa25d7c59719f12eb65d5883706fa548c6514b9198ca0f645d348ad906e0df4133827501d208bc054952705ba02dc1c5840107f221b443783d707ce0f7417785fd0d324cfc9d58be9170e548c5e88cd30b6251f40e888ac970f2e1c16982c522852e1e89182cd23ad2296632944d174d20de1be885d04ce09d4074822f0152549c18082dd0506547c3cd8b911756229420083f910860f5c1ee82ef0d1218142fe860f0d324cfc9d595192a0a0ca40168043265612b42f6895312aa2564479898912fa2eb41c98b87180a16b43559443100620dc3cf86fe975b21742f689551312254c4798b85170e30142d686ab17f644c4a2188030cd6199497a82770f9625825c2cb85175a44bc16391a0975b0b541679114970b3e647e382c91ecd22963cd8bab17220df442e826704ea03a411780a92a4e0a5416e80b707160e5c4528b8507ba2ec25d5c22f0152545a452c26702fe330c476895b114a17b40d584ad00e24caa5c2c85d17562fd45fb8b8517fe16b41ec94ec97572eac5d68cb3175e0f6465a4cb38ce22fea5d6ccb307b22eb25fdc85d0b5a131c35593f517f3255c4ac899312fa2fe43d34bab97f619c466b8bad175616b426386ab0fa2510a66bc85d0b624fd44ab895312aa264c47989890f4e51f441a8cb30d5620025fdc85d175e32d42d8947d260e4fd25d8c27507fe211c42088bb01d208bc0549527072e0e2c5c8837d10ba099c14a951f17f6003c021804b055a4cac3028655095a17b44ab88eb1986315c133885d0bda25644be89571326228c5eb819d0ce21ea43d38bb11076174c2e786ff0e0a537c3fb82c722692fee11780a91722034a5d8c7a90f4e2ec45fcc83b0dfd2ec63fb87f524712e461be885d04ce09d4074822f0152549c180829501920f9c9b983ff11760e2c1cb8841108e1e045e9932b095a17b44ab895311d6264c4a18cc318ae2cdc0e581db03c2077c104937505de12ac2fe860d267e0cc41b187450f5219c45fd8bf517ee2fe42cb9458966f185c423884124f6096c1569377166d0df613a80e9045e02a4a9382952a3e2e441be80c907ce4dcc1ff8397074a21044238bd3176133362f68c09998623be477895e97a7185c1418061272600ac30281db05de4ddc12d4bb1aa0e4caa5c8c22f0152547c13a885710c6218420083a52a2e34ea1bec26704ea03a411780a92a4e0c0414a82dd050602dca8f9521264a0e5ca82840107f2210c420884707ae0f749ba82ef0bfa183c99f930f0652010c99584ad06fa0e1496d836102f2093c3a285ed12ae264c5d88c09172222a42c8858d19a1) (ReplayFast.packedGroup 6 0x10fe23681fb1769103620685e10bbe10fa220c5e10bbe2af42208f11178a34942cd8cee978b3c442f085df0b4e164c6764441957a080422085df0b96211c126821f07f92af655e8ee10bc22c746704abd8bbe178468d85e31a1210f46704aa995ca17aa220cb7b1bcd10fe6938599179110362f085df0b2e16c45e2440b91a60552100c201164e102c2f08c6c88172c74770840d0bc6178468785df1a1a1654788844508862aa423484611b5e3bd408c8d73085e00d420584091d9233c4684440d963a3b842f085df0bc610f4220843f1a4a2af42588ef508d211942058409081a36bc7888d1b023235cc2178ec919e306fc2988525084610846f38f211e0a014431f81330e4a4fa2593c5e30966136477a4b1d8bbe178c99e963f1b5e11f478e44b38bc2178c2598b2f163a12c459344b38bc2178c25984bd0992336a259c5e10bc6343c2598cee96f7148c28c8f212c8a3c125bcc5e10bc634a46888cf10962135c77a4b5f90c6134c9ac8ae5a8261c12100c5e110a6211c100965116f508062f08b4516f2214c12c8e61062e0c4c5728b5f04020c2ab28c7190bc617845b685df16ee58fc5b1964f887a3b82b26c5a319dd592e2f085df025604cc0988da71b221d04286564990361722b23c5e10bbe590ab1bd6371b5d591639a9390ac8704fc2835641880e2412b1fc5df0bc658f634b8456ac77177c41085c8ac73018c21156378bc2178c2168d9d086e108c0318d40ac6b31dc638859718dd200e42e8802ac671f940f583d2ac631a34ad5c6272b551cb639687d1064958be2d687a3275e4fd2b16c27307521002a1bc06d286d58ae2eb85a90e9617a49d787a2ac530f949c44b3f96762cfc59e52fd90ce4bf29a7d34f0649589e02d829cac4b1f143415599813e11b4acc472b8e561cbc1dd5545813e1a34aa25623a58a4fcab10d5cd12722392b0ec4e30b225872b0fc7d90b0d58762c3856b08da338ab0dc6990d89586634c86c0ac2f1e4c30c561583f24b1497256138d2e116ab08c6050555583e350845c8de711dc37986b0ac1b0b54892560b8dda135ab04c6ed09c1581e04f846f018158162b395f92c0721ac42a41b7838a06dc12d509d8dea4272b00c5c903c2174aaffc5c90ba657f60f0858eabf703e426c55f98ace1e2c2af55f7859e0a32226c09f0d1a1132980c7e9260157d613b893b118625faaf9d59f03f2262c44e92ceabe30dd415648c78fb6209243ac29f118e21d2af7c19d0abd57b603b8158889b11bc22655eb927657a644f8158a6c34d849f955e78eda2092af2c0b3016a0f4aaf1c79718cd57862fe85fb09221094aefc01908b54a9e04f868d08de4a9c22655dda8121042aedc2b1051557662bb939aabaf0c944a883d90ea957564b289910f4d574e316872705160c8c46f88b8aba3264c45555cfab820a2aae6c1372b99545e3179516ab9b1cbc27955cb8f7a159aae4d55912d1571e233868d0d690e561b48394ab8b002c19255c38d2e1b12ae0c8c112161042adfc97712e122de19288e7116d56f623c936480b309e40508059001956ee2fe860d0ee556e6098803f02b24d3c19155b78ca654e2adac1ef01a556ce462829cab63008400980ceab5f006406755538086554aad6c01300420332ad5c41125be1ac2ad4c1ef01a1569e15a828aab4717fcad155a58042034aad1c6070d0556863cd8564ab0318c4ac0559f8a364b6639292d886330bd418c559d8f3e1d4aacdc0130036024a26dc49109b526b634789acab3315ac2275595ab2a25caacbc0612ae556564459562ab27030418a82e0ab230c54358558f8e6a4e12ac6c13302b1562e3dc867cab1314c42b355878f361d4aac2c6310e221b02ac1c71109c15606388867caaff003c06a557d91d622c2abdc6050d7955e631b87730c1a1af2abbc5fb0c0a1b02abac1192ae701140de808eaae34af40d3556f8a7606fc2b1556d8d2e4ca2ab5c63710361dcaab4c9770ea5559e30286c4aacb15dc28248778e6a04fc29793848cef21dc33b5563813a0302ab0c11909c1557e35080b505e15576348844caab7181422d55598bba038c12255578cbe01b415755558d2e4c6aaa9c08f2aa30064066554f808218bcaa6c411121a552e46192e4aa930124aa3c21d283d551645c88c1117a243c445896f089a030425f86b0aa87027c460888b018555060b48566aa7f124435b553d80c64e0aa9dc577263554e62a2953580c6109aa99c0a30d22113aa98c09f018554b62878566aa531bd435755278a62174aa91c7e90ba5548639a8772aa3b05243a08330aa331a5c35e551780824b92a83c96f0d5d236e46d883eaa0b135409354ed83462b8a949c727026253b419188e511be22744c2929302b153b61c6838f29bf05649ed8752a92b1bd43585491813a030aa3dc88711794e5e9cb828aa58700f40ac92c3051551662a2938aa89b1514a01c653084d4f4e397813709e14eae97293978ea64dde4bb88bea6171c9c3a952f58e6a4e6a959c061054d4abe26a9396a4f70fbc3e88964a4bb0a0c14083088a07140c2a94cf98e7e524266bc7d11001334e34c86bc996b038ca4a4cb3926e17e24a0c843109e1c62497c77b0302150a418c0db128224f44978953091e20c459b4c9984e60fe2602c1eb0fca162a5ffc85d28052fee07280e700552fde0ee81db1763022c044802a9757)))) (q (q (ReplayFast.packedGroup 6 0x3c8428785e10bbe379c29c803f25a6101c482890d1cf6227c0988158942b17842ef8a151e0a101c48296470a0e4e44b228e7b1bce006c30387231e424d2c7648b771e2214842058ee10242178c232841519b12dde2ef85230b92172c3f481ef0c561d549ed8950942b08046d785df16ee3c843928a151e2217242e587e903de087431585171bce00fc55e815c942b2ddc790840b1dc215ac2898a1496ef3c745bc8b771e212de62ef964896ef102c770856b0a2228562058ee10bbe119467142019e3a102c77085df04022ddc788846d142a5914782856b0a22338a50aca150a4e3c1250acb770a6a3c442058ee10ad6038405b82532866143c01d809f024217842ef85e31bce07ec0998a15177a055444b841510e23b24028842296ef206c2988b769113206c2ef85370b91080678e8f2111123c441008b7916fd2ed6234841096ff591c782872508163b8407085df08d200ec3158517082224244bb87550fd205a42e64b798a6608065da8de716fe2de41004bb5816e093412985df0b9658ec1114b818a4a56347824b7f881611a47704b798bbe07bc0fc85cf10423ac2444cf2108163b8404f846d00762dfc6f381fb0186222444d8b7896ff00ec2058ee108da3c8404f862b0a3a2ce4486888d1186030c0ff8eb106a64b947064b79806e07ec290815c8817102c782853f8bc2177c2f1845908ae0084306850c887f57a4486440b8bbe178c205933d1b5d102e070840b1bce05a4070840b1bce58fc78e853f087e3c445bc816f0242177c5bf83531d612dfe3fd81ff178613945e64b798816379cb1f843f0a7e21344238b7586a620a221fc40b1bce58fc29f85df16ea087c5bc85cb0fd2143c21f4b798bbe173a5bacf1d16d638fc3478eb116ea2ddc287847d0a6e3c844d292df26a52dd6426884706b2209229fcb6b1c7e0274070840b1bce58fc78e868f0bbe383431480390a7e05bc5ba8b790b962dce3f48f1d03de2dcca4e4b7996ea05bc5bbc5df0b912dd67588f1d016e2134423824d04a63c4441482290ff607fc5d4453fac7e3c7423e80e10816379c0b480392c7e3c743148b6b1c7e0274347853f110a223444592a912ea230417086b105160c4c7304b6b8bbe178c5b4c0b50d42117a29fc0392c7e3c74ab185df0a7e143c28885171e223c8440f85cc8a7f027434780390c522694481890d2552230c170828b06223982205c40b0a7b58fc78e440b8a7a00dc09985190816269229ec5df03de07ec0fc8f111d6214f4790881f0b9d14f60fd8f1103de146c21f85df09171fa42e744898a7e14f4245848913052d86b238f048403143c29985250a62379c7828f21007e4b4c099840a81c3177c10080e10fd2173c0f785c90a1e178429985250a62379c7828f21007e18ac099872502aa22744c5840dab0e1592070cb6b1e3a03845b08b6b040221344238b69081a14c4412440d84022d845b4881f0a6610346f34b6196d60804090884d108e177c2e585c916e62d945b084e51e0a4e4439a83ed10492dce78e80e1963a119c77040dd81ba03844384b7193261e9a5b5cb710402177c5b58b7f10363c84299964716e6145c7824b6bac7e3b845b882010a6604842f1964716d613947824b718bbe178cb1f8ee116ea2dfc5b8843d16d12dd66f3963f1dc208042ef85e310363c845ba852316e62dae5b0843d16d52dd679082010883143c2928f05007e18ac0998725164d10362878f210bc2177c01f862b25a62434484889f12ee05643aa812b02661c8c2868f0484032dd478885df04021104206824d04a62ddc1a8822696ef2dd41a5840c96eb2ddc6f38f211e22177c1008441081a05cc1a496471d623c143fc851316e92dde78885df040211041268253029a2db61f3822696c71784ad04b3f8bc2177cb204b3d8bc2177c2f184210846181400c845e96770104ae74b3988f61042259c5e10ac908062068f11109a211c2598b390402209a59cc7e9066620741a483471cf63c846f38e0d02621c9c290862d007a2c9e0ac8abda7b61d52259c84d108e20a41a58822881b3c44423840d0966213441383ed157a177c5938b3b0b5e2d92593c5990b2a2ce255ec5df167a2df42d18b6689673c442598abd170216845b34abd8b2e16545b444b39e22177c5be8b7f0b5a2d92206cf110bbe10341008441967e11045be85b116fd11062cc85a5170108062f0876f04011036423824d07ce0ff2100c7670ac104862f185e102422db42ef8b7716c610f458e8ee082431104287840d024205ac6f3803f0a4a14c47828f210e4a04ccaf584f082430804220840d0a1e177c2f185cf024212cc40d88211e423ac431585330a4a379c9ce84d909ae3c1401f81330116046435d80d51b5e585470644b390a6211c259871916f112ce2f1960a887f177c2f1933d08ae58fc6d786891e3a189c58e92e11349048677a8853108e178c090871725022de2090cef50966206c410853302424e941b241219dea09642f0824d0bc60484044842308563b22206c5e10bbe3c442068d25087e59345e3443f881a110412994330bc2177c69285e31a1e33bc99e964e881b1104126816f1e22178412985df081a089c1f6843f0b2a16b4693443f8bc2177c676859719e51036220820102de4e746f38f1110a6213442385e1081a1dbc4118b272c7e3b8421f8daf02323bd438f84cd16f1) (ReplayFast.packedGroup 6 0x3845b2c42d142b374410084371a8921ee2f085e30c8a190c6df84291ba1061650a855e81c321ec070800d16f2188401d847b030a2d9476c8ee90a221c94208890319b2258413b827d1bfa0d047384cd98bc2178c32286431c3210a475c4b65801a188466c843716c9336623d803b0a22566448e841096cb00345bc8b64830b00345bc8185086e2d966b58201085a3b020d4c8a103550616006818503521e7621b8d62835303840c28ee910f600342fb81a8890b13ac20c8870835311ec01d86210a221044484897719b1061643d80e108f600ec00686210a2210444818931108e1784428848b030a39fc1a08e15035235ec0de8565066e1f1a0d4c90d118600ecafb41858bee21ec288847b007600343108411120624c42b584f309da0614487809f089624244bb81a90ea61e7c5b181bf086e355a0d4c5df00e206f43a9879d0f3e33d45b2952503521214450893d0a8533c625e80db2a0533663a981bd16c52f26030809296ef17842f18e2f08523b4243dc87b15332de4780487b9dba038443d800d1e3200ec234861f0a1e104448489770e4a561c00685e1086e15940de8d6e90f700345e684371add07d6423885110f607d250ac1bf0f8d111e2f085e30c8a190c71184291d8903860068a1516ee2f2467884690076003431096451e02027c2f085df0bc633cc6708ce319b22a6420884e909d6111c481887112c2014420c80e099e711a4b228f010bc2177c63784e518d933c65e4884d19e233ca58ec5df0b3e2c72679d645179a10dc6b54cf18a2258725e6c5e1037a157a381d4130e052f26b228ed91dba144423d8c6a96ef591405b824d04a6177c6f18dd5044a37742b58b770a222efa5bbcdd51bc659146ee856b08da2134b0e85df163b16ac67a4a15801a14d46f18dd508da143c50a8dbb0c4600e4ae0828e942b2854498850f0686371c24585271bb9285604f846d110a22e41478dbb06aa37340ff948a851f188c147428d859a0a32245c56b2b99038631f934b1d890036006848b01c217840ce876b0ac903762ef85e3267900362f085df1e42037458e862b1dc211942348f111b5e003450a85cb0b9207bc10e87e91bce00fc2068f05080e24149c88e7b0e462dda206c725157a4b3a006c0dd163a3b842328f111e4218ac070819d0bc2143c2928f050e4a10345e68de701ba2c7477084651e222f246b985251e0a04cc7908725006a143c4c2898d126213cc222842f00192f3606e8b1d1dc211942998f109793037458e8ee108c23bd42f184691b5e2f1608c84d89293047c26c448b81c206740fac5e10abd037679080dd0a1e285206ec0dd007e01046f38e0d03ea0d3474a41f581c2067442385e110a20e2c3e3856481bb3c843158411121225dc0fa872501ba1d4a006c00d1d9103760708f2103ea03740a684e3033a1e6c9ca848b0a7123ee133886127ea14f69d787a689171c943158411121225dc486889f0bbe4b3c3aa840b83de122a06ecf2103ea1c9406e862b082224244bb80e1033a379c29e879b0eaa102c5e18f108a7b3c840fa872501ba18ac208890912ee1d342058de70fd23c442ef85330b91102e2b587f50a7a3b820fac0dd1e4218ac208890912ee240c46f890d01c234f42f085d50bbe3c1420389051cf607d45bc8de683eb1c9c44f862b12a204c43aa875304be074c3968325064616942b883d902fe251c4a488eb11f622cc661805928f90376790862b082224244bb890d113e240c46f80e11a7a17842ef840b1e0a101c4828e7b04fa1c9c5e28f1116f2379c4a881310ea6097c0fa832301ba16c43aa40dd8bc217542ef85e31a4a344c0c3883701ba24fc4584bc59e4224244bb890d113e18ac5e287e90a4a17842ef8407120a39ecb2385cd1bce07bc4a84bc59e4217842ef8407120a39ec3938754978714cc9ca4b818302099c42e93ed27e9102e2058f2096f70e4c960440b8c561044392890912ee0384090c19d0bc21032070c40b1dc20384346846702423c445c08f050ad614445de8b7b1e421c94279800b000a113c48e936496f72e0478281211e22102c770856b0a2203845de95cd1cf62dec1a28de6977b119c3468935126e2484484844f00064d925bdc1211e222e04782851108163b840708467007e04cc5bd4b8182423c44070840b1dc2119c2f085df080e241473d8b791bce00fc28f813116f710fc9b24b798a52591a5b9c5fd05dd04865b9890d113e2de46f3803f0242143c5c0400d8bc2178c21484231c4e014413c800c96f314cc0904b738242143c070840b1dc2119c9b2803f0a66379a5b0c05510e12856291851716c2379a090c0e108163b8423386a30242213442385df0b92172c0f78a151b5e08741108de7104a00fc5bd964526ca338c782890d09d6227c0aa4a158bbe172c2e480e10c4e102c770868d0d46027c01d8b7290f706fc3e393b6840317842f1963881c3038450a850f08163b8429385350a623c146f38f11026600fc232856b040210442f895eb09e5080650a80e10a4e3c1429a8de7007e04cc287843e81c328540708f110a660802220c87b121108060708f11142a149478e82011b5e3c846f380e11e2228542058ee10bc2178c782813316f2118477a84d9023235cc220842f0fd23b242108b7f8bf6559a5bcc03f1e422854287843f25a503862c88a1508163b84070846502de)) (q (ReplayFast.packedGroup 6 0x391e2168433227138fe71f842d085649b271fd24d0866491271cc645053938d621b842f248538c67188fef085a3f72718c43308563f82713c437085e45aa70cc5e301d6096a70ac2810806197c9974c678a4e319a4fbc59927e927d64fa89f70c3138464a689349c1b1b8430c4e0581b612fc367848e9beb02cc2bf845c93370a2c4cd80869b8f0104aa64dc181520bba6d7c271134e2ec46b9c5df29ad34f6436962c9a7709bc1fe4d3783a634da69cc263040934de13182069a6b21846034d339dd22dac7234cf78e4e0c8a41bc86104ce52dc41b4c6f826604c473b4c6d862e04325e6c03d258a0a2a5bcc5e317892dde29885ca96eb305460f84bb18412d9649e8990967b18ec4574aa5aac638d24d6c5e309b1241610d944e915f011c06a48898a361d4a443c519176921ee61584b5183120fe0fe87f90819208e9bb828a8de700f40ac46ad8bc215943b5855e8ad717842f1842089d718342ff86c4890b37545b58dc088d7061450a44299bba59046e3428f843a177c29985ca830b0614147821d0bbe172c299818488331c6426b428f817e58da0c2c84d108e0a3c20c8b7508320a3c214835908d63c9478c87fb030911ae23587f50ff20d4c759446b9e2a1fdc1a98eaa885310641478853108e1c6400688510bbe0d641a687c708d610a47348e490f3e34e469a85951a0d10a621486f51e4a3a643cf8ca6885311ac2ef8d33085234da235cf151cba3c6474786f50f3e34ea214c59519ed106614780bf001a213442385e10bbe178c6bf887b1bd6378c30e84191bde208c3fa933d1baa1a342358aa5154e33ec2b58ddd120a371c393896312de1ab220cc28f017e35fc6f18deb0bc6177c99e8dd508d621344238355105258d2147c0bf051e4e946bf428f86b2211c1a9884d104e106414785df2c691066147800d108e21441ac834d1e321f1c747879f18e90a3e14793a51b550a3e232963f06a60034426884710a2177c76e8ea306b20d344138ee90f8e3a1c3fc879f1a72165469a40c5826e1cbc45b40bf818a58fc00680bf16c903862959644817f038405f80c5083200345b58df10852382423f868f013a187401d828f1c2a2de47028511134a240c4868907126222344b7834501861ad46fa85a52b99106600680e1018a10a420c4447915e20fa214c533179a10b421b8b3d1abd1066006861d16d610a420c8e3b16f238e428889a5121225dc2428725088d12165b583591c8d111e3fa874c883300345bc844709d6187420c848506b23c3439783411cfd13ae00686450c860d645bb448588fa00ec347827b12c625849758887120652442db89a4888f1a3c13d861d051e111c78085170e4a4ff44d24429801a1e6c2f0842d086e2cf42b281bd1abd10661ac8f18851f14744d692df134903860068419018902fe062800d01c202fc6f58429051e14fc78444298bc2178c322864308510a3e147862304ee177c2f184850d12115a147c8b9051d12164b0872f0e4a39f41a28f2488332cf42168ecc817f1214347809d018a02fc01c800d0c4609dc2ef85e30a7e116422b8e59003218149a58e4f0c8611f42f085df0bc631bc6348c6d09d6106427493e8890b03145b580bf1c610386b1f80c4817f0314b1f800d1be622f44b78623018a2dac42988470bc61c6405f8dc11bd61a3c37984d71bb102fe42988470e32003405f80e12c8e37cc45e896f1182242c01c86230bbe178c22b8689090a3c5478485111671121623e949481c337cc45e896f117200e431182770bc2177c2f1853f08b2115c04c80190d1218149a580e10dea52546478c9718f611fc78084851d89038628788c1121600e43118b391e2902fe42988470e3200342998df3117a25bc460888b0072188c2ef85e308b2172c2e48457013207bc3f48689017e03e408184dd2a523be2062c00d0bbe038450a80c5007222246d78df31182222c2998d3d1dca172c04f81ef08d2030a69ec00d0c4600e46f985331ae634f40fa4daf81c228540628889007200343118e531cca4fcc6b9c46f0d1a027c6b9850f1b5d2226299888903e937ce01c8900818b00ec0624de78a662f32062c0e1142a03143a2853303e936ee26b8ed49a1b04dc19240c5942a03844298847049a031438c88891c2a0d4c1ff40c581c228546868dbb018a2224774418586a63ad2062c469001a2224688800d0c42027c2f180c509ba143c07c94c9082103160068621030a243444680c49b7738441ac8f249a1b2854070800d10a6211c35187191b76343428785371dd239a423786f52c6134366868de71c32383437a8e6906b237ca70cc46f0d1a18742f18e59292a25cc445960701f2040c26f8eec9c1b17842ef8c87191e139464b4de79bfa0d647744dbb90a6211c3518719001a038450a8d0d1b76379c76c8e530dea145c6434de7801a18742ef868d08de379c44689750d6a4d4ca4a87e925d2392a6f3c46f013e177c0618dcd83de172a6e2c21f0b9536ee0708533142936be460890b176935ce2ef88c1117a222c4b780c326021ad2333c66712c134f629b800d086e2f346b140c58bbe178c2e584dd03de03e406244299d9a10a47154d278d320bba688c437085a10cc75e82011acd34362969646830b211c2f08851030a2ed428793b699e706fc5e14a15942a3366216800c8d5b1ab437a8dc4942b285400640e1801a) (q (ReplayFast.packedGroup 6 0x18ec37d884f108a1f1c18086fd17d22bb4200831517ca09241398bd516821ba45c88071274251241c38bd697232bb426e90668df718d431d884f108a1f1c18086fb016e0f741f483e708022f645f58b8317ca09745c85067a0ce03fc7f84ead868e0a4237bc22101a10c0618b867116290a46422830122660a441fd437d8a7a17b2148c84b108a0a44319863b226a1bdc1ff928f048e2e9475694d706f93ab63b68ca48def0a4475691690ded460e44596068def18ec319876d0dee407a8b4c2911d5a18cc31d86f9227e17f4915913d08ce1db463b5127862e2baa888c5fd0bf6407408f8e1901d21baa756c63b0c661fa442283ff251e09cc123827501a2407c75680951ee13ab689a884b01fe2bb4a4a82bb07a6449c88542919096211441282911d5a4442810d0210bd9443e3be87a6a043255c3be8b709d5b21147568ca517ce1fdc1ff827304ea2d64589807f012a3dd2756c84b108a3ab43fb83ff251e09cc123827501a202548108f7501fe2bb4a4a82bb07a6449c88751118522459c89a4eaf80c64e02756d35729010a464258845104a0a4237bc47d18ed0db65f586ab17b50a46425884507fe091c14895112222525a14cd17905764002148c84507fe09d4125824704e618d42fe884b10a648f414c8be716b22c4c03f83111fae31141488335072e4adca3483d1284e0c1a14cc635069a432c42283ff04ea091c12e928f0c361b2437c86f729021aac3fa87eb25a6240c484897729421a9431a9183224e45a413c88df069a432c2918eaf1d5a17f430d884b066a0e5c8f283d10e4e04c4a2882eb12c21d4c67b832512a61ba414c85eb06d952861a690cb1d5e3ab419a947d23c952065f58317162d51f609887270d1e09ec37b86f90a4600fc35587f50fd64b4c481890d11be51444b0889f19ee0c944a988a70f0625440ac83b30bd625a40bf8207048a03ec5885133860251f4899884507f551f6319863b2285498e3be95d48dff1df437f87a7132625ea89bc0e9060d44ce1809133226e459c8a1523592b225f437f51678f8a1a1289bc84b108a2094a88884b108a0cd41ff9481292d44ce91d8635226d440e33a8be68603211418083faa0eb2f9c3378be8a04702a4067501d848e094408f4f69a4c611a483a4301a0460c0437a8be7057a0b5463985fd1ed2407423985fd0eda2114ab3947d220e119c91a9104a03b212c4298845104a3294a3e87f7221e3dd4a5094a49ed317f42fd91031ed25114374847d08ce407499491328603408c8b391371096211418054d786720f428b3c84b108a579c8b354b78232010c06752359096124caf2845aa2cf408c89b884b108a2faca73954d17b20f4419c90230cc618f28b2c0ff15d9412e1368222a04710cc42588450c76209491a86f52a5248d437a85fd18e62f9c15e82d52096459c233847d22ca48ac811504b98e617f4233847d2096535c79a94b7085a4122a6bd4d724563f3aa6bc84b10a62114a6b522b89264ca2825c5fd0bf63f44825922b288a1ba499452359096211431d8825246a5664a94d52928f9566642588450c76209491a86732a2155660c09466aa23212c4228beb2a9a54445ec554d87b24a3c5c15235a46a10dc21695591fb11d96031842486030af416a910d2a9a0c043b28824ab0f1c9c0988324aacf2114a3e83392949556691394b7892e4bba893c5fd0bf652da888c33507a10c062fe85fb1ee60184a2295f1060252948939111075a318c3388c64aa9b17f42fd88451ee60184af894a5292d55160988cf6aa53212c4229511866a0f44a73c24707fd535e95b811907324e82a3ed28f28f952de18082ab00320bb2a52c84b079e0f4418080b105d952861ba92b6a93b0c04175549787fe4a3ca3e831704ea52565758b0507b22c5aa40c24707a151f65d2837d194951a60e0808ca8bf17fc2fd83752be2006c198440d8a361032a19c0392c454d8601c936088c7118caa2541384ce52829fec84b2a214f6e132945e907f187cace45158a2a20fa443c03f110d4df642c962aa6ef1894af9534b88ce58c2418c4b91061229613188a4a6032174a7352f584ca5292974c4cf28d14b9677089c09c97193c72549f784c627da69bc5991a6d4b8601c828aa58b00f41454bb580762ed259cc03b16714abe31395c6a52f0fccaac527d81c6525a2f4c5d70bd1490e43089aaa2d721bc2004c678f2e319a58ec5b51639140e3c7850297570f645d551398a5251627f0c2632901266613d899892ff09dc4bf4fdd808e4d120c2c14d030914be29792f49e4303ac9574f1d90d24df2788c5df252d3c1614082831df3462c17a91729deb091c12881249dc30c445114dc78c5e147c6e34ed98dea2f9a764c42d1f8d3ad65c282c505a63dc2605cc0b097a3042759c09d0d1e0b82758c57708b93aae31987b927693a8e327865110a90e5615983949d3316c4a024e7d8b8639f274ac77d06e13a3e05480a506153a1e2f594e9091d39f627b8e709cf70084009811b042e0332738c1e10b153996042838d18653986427884b0e864eca729c6090c0219f2725c6930c62186267ec65708492cce033825a963349f458c8b210972337258cc4cf096a2c62591cb33099e13342608b22966733f459984c3164133f626884c519f92eb616882d71759392613680e704b538d628e852321e538c671884351c69) (ReplayFast.packedGroup 6 0x10420855e78efa0e443d3523590c648d42f64c8b991616b463555e590c61334a3355b39df21be48bb82f5231953ce25d9448a33f467c2b354878c9a106aa40c46726c951f60f581e30a1551ee430929f83564af43d1524b83320e1a898c85f13554446ad988b89fff50b406846ff8cde1bfa1facfff085e492a148d29f020d09de326962680f30a4403c827707e92e4642286eb874a1bea1fad13105620b2413a911100e22e4425688450df617f42fd83f5045e1baca22849318e63274a3d838b073e0ea462b8b5902fe3994a3388a1105e4d46474837287eb44c415882c904ea44440388b91095a211437d85fb06260fd43748493188630eca22886326a251ee3429177204e11bc8b8535187160e7c1d49487292d0fd62fe85fb07e944c613a8b9122222f9c03884ad108a1bec5f288632262071c5a0513187160e5ca3e50678072558ca3d828a888f1f1489843f5845e1baa13bc84500f21bec148844705620b249a8884500f209d41ff83d7088e02dc189827707d60f841fa8b93188630ec61c886304c6131c2d781d128390fd613a86e907ea135c8334277888e0c4c14882c900f21b2413b822f172631246218c3b10b61aaca7984c724690fd6422827507fe0fd437d444780f2211437d807904ee02dc5c1884504ea0ffc1eb8be70d92547c1d2839707ba2fac5f48bd717b2216c3be83f103a21f445f285d7088e229213bc84504ea0f9c1ff41cf90962114af340798522073cae386e904ee21145898c7b00f20fec2008c9d04de12f45d283d716260f741f48c63194a1b547f04079839e01e415882c926a30e8c1d2839716b2328c62b92431939073e03c95c70dd20bcc42283171612579489381cf07f61004588825d09760f5c1ee83e9160a52040e887d10b623f84a21895312aa23cc99894a926a222920e7c31705620b241d183a5072e42fc9108b0324862c4203cc07917cd073611b820480f35794ae386e9108a01e40e783fa80f307343b695e5224e571c374861b074601e2af2c845285b0f9c94741cdab8e1ba442281cd07f6100413781cea80b02f45ed41cf87ae571c17983dd07d22f9c8938aed2bca2f945ec94810b623f840e887d112a650b4a0288f326a252a20e6c61b039a073c1d183a5072e0f741f48be72b8e1ba4364912715da2f74a408bd916822fa45eb82610bba036c42d83ef2be707443e88982839f186c1f381cdab8e1ba4425884507fe4a3c412827317ce2e0c03cc3a5072e09dc5768bdd2bca2f945a0948105122fa45eb80db10c616c446083f102fe5124965807900e607340e7887cabd323ac74a55e595da12fc5ee55cf8a46553a893d1271705571e80d8be716260c4462255c18bf656742fe85fb0dd6568621280f1060d5676a94806d0dd233f2accc3dd05dd564e29d8564aacf159c2b285250aa5554616982b922155536aa68fc7057a3deaaa6c2d5057645829afc2d105723d825c8c5fd0bf64d7c5c88124a56f02ac0674f6380be154a1fac04307e91a960218f6287eb03a41fa92b70d4954a603682aaaa233d8415e8f70a6f701a49bd54e58efa4df27f2cfe5085a4002874c06b0a9a109a180d0e90601477e71a90faa1d31bf437c90f8860343a437a90e685230c0414891df29c93a461ee83e918c63a4465252eda5da1abaa72d4e5108a100437d8273012953964228be708021bec64e827316262d6403f8311188a1ba463d84bd09be3db24c1c77d02fe260aa6bc6b304b518f61a5863ca94b2184a50c2670bd952760079550a037406c18983171601525e5a483131681521ea3e8313186e51cc621547d97ae2f94a39c17f28cd419e2fe85fb20cd1a96429913728e6024c0d9825b01621a92a39c85300321a949fb52b79096214c42292b700c20e740495469a98e2692352c6a5226d4dee1bc82aca2631ef431e501b95da0c545ea4f73810202145764f6b892e01b42124f63814e083406946a5878a5192148c30105220f5c42291df07ba0fa41f384010df609cc3524e9980224dea46bcb491886512461b46a5a902025485f8e990d563dcc35586a50df217f480d8f6d09be120c374849301a20bac7b58f291ec6027c226803b124e235c4469592a0370b440408aec9ee73d9c068901b01fe2c1a74cd1311ee60b445ec8b8317ca2bb43e88e98925b521c496545183321592756cead17b9509ea3985eca3bf0c04148834b074a477a9d0cb4106260c5c5a4822f15c5477e342863c9d5b10545f04301852218ec31a83011d5944d6430837c9d5b29b41eb8845109e0d1c1ee83e907ce1f1c20086fb18c632945d28ca3193a097458988591d231b5498f4301a26a0c041488ead108a1004139824904ba1bec31a863b109e1f1c1eb835306760f741f49221070a5204748917f217f2b8c18b8b409d231aac35285fd0c361b2491190bf23be3a443a3803f25a609f4098949d05de240c8b0809911be2584438829b064545fe1c8839317ad3a4674892231d2642fc8ef947d22fd4cae9f685eca443539458a513586021bd489a430185220c0431a83470c76213c42287c724ee186c422884f08020924139922106a60cec87c9205070a00fc291929322d32f5c5f4839116810c0618091359d5a211431a863b109e1f1c8818ca2a2234444899c255023d419e9958127172303ac37543018522211475683010df709d420043018c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc285fc2672cfe59744ab475b84ce054c9f693ac8dc758dc11786e28dcf12bc63946e38dbe42fc7b980952d0601e437386810dd249fc26f8fef0dc620bc910875b2cb120be33791028dc71b7c85f8f73012a1ba493f84df00f21b9c3408fef0ace1b8c16983a51f851b8e36f80790dce1a04374927f1ee6137c7f796830dc62f9c37a8ff10d7e1d64b2c47a985060a0489b47a58f5220bc3d2569787ba2f62b41c6df0dc61b9c03c96832d1e0c5c5378a7126dd5a3e4e189c10c315a0e5118a2526dd59f63bd87a6ace30f741fd50bfa17e2d62910d22119453ad675a82d1170959a60f08224acc75a0438d407980f258de4229660ac4f59a45f253a197ba2f6c93e8be299bf0c445834c9b8b4e16a463b4c7facc62e0a601cb0b06222f7a4d0d3a117d5111eb3e968280f301e4b1b84472a3e2d7231ec0ad05d901e622380790dba300c4d0867b0e361aec63b8c7f0c7a2faa4d0d6372a3e111c03c86dd1342326c68c84af1a01326e26084b519bd26864d0844700f21b7464d856698ff32842588c7e980701e4b3896372a3e268403c86dd088e12b46018c9b90961b244278c77194e328463f886104ce17b44ab8953127e24acb13927d28ae32d46498c9b082610ec27b95f38b1e093c2a952f782fe3992743d2f71865268603c86df2c6e111c4d04c0380f259c42b349a1aa3e31223ffc0e3091f061c24742058ffe26841024bfd89623a1a5c5c3f3182e30b42ee88592cd60e5c1ee8b8b17fa57cc60154c1a982335a247c4150f0a123ab46c5250b1d59d62b2968d0acd18f638d86390dbe17ec62f94452ce9111e223863d2c6e01e436e86df0bf609d49f7968f16822d445ad8b570cf612d438d863918bd5a3e03c9637108a1bec31e967107161b745f48c7d193e021442e84b528ce05fc1cb8c58888f01e4b1b884529661bec1a3863d2c6e211437d968f16b601e43858446ad1f01e431e84ad2c6e211437d838b2ce20e5c5f48c9f18b20214b44c17f2c9159ee16482b11f01592642e9466ac2b110c4b04c6998d231e42578c7098d313046345021a43210b49064c5fad1e5852400c2970fa2592231ecc5f2c6e01e436e86df108a1b24a5986fb07ae18f438d866320425a241c588592cf616b413393f512ae254c4aa899312564cc44c4910f0f4e5a4c41a8801098202141339525047a08dc233847d091a081cb358b9aa0430e2c42c8b5116ae12d4b358397166a2d2c1319020ad1301e4b1b88450df65a24a594c69896a31a2b4ac4b517b95a2636f86dd2d1159ee5f28c43072e59eab49c39717ad18f642296370df601e4a598c5f0e1a0d1c31e5691872e2d2ab3dd67b18a958be42c85ad04ce2ffc41a962ead1321646348c3b18e22d3c07183f32d115a3627b95e298bf01e438586390c6258dc36e86df0bf62114a5986fb04ea0f5c1c5968d27de317c5a08b5116ae12c433a9615a27e0ac48b94c5f8bf601e436f96370e1609d49f796150dba18c431c94b307ae211437d838b2d1a17f43648c5ea7df51149f7561580f21c2c31886dd00e2049c0739614ad1b2f6c6348c71169e19d498084b52a9e44fa62fc38b10b259ac1ee839705d65a34b488bdd18f230f46278c5f0bae099c1f9877d0fa259744b3569190b217742588c431746318462a83f32be7038c12f95f2ad1b235c77c968d2d1f0b2415e9106ad1b2f94a248bd6ad172f949808bdead1359ac1ee83971732317462685b103a205fc965568785aa0aec163910aa603099c9be874b106a4c02b42c5c528755a0e5848b0709622c42ab8d5710f455a0636e84d8acff21842f6567d897a1324634548387160fea083d483020d59e619392daacef10dc8c5566d83320e22b1bc09500f21b7436f86c92cd659c4b3280d12cee599cb31967916123dccb1b8b170d7659b2b1bcb0101c60e4cb1b9668acf70a5c4d556798dbe0c4403f8c3b098a02f433a8f3b0e1a3d02b3bc0d1012a1b745a08aed17ba2f6c5c18f73097202f426c8f3aac6f097cb1b8b0d10b216c40d684b51d0e2c2ca2484132cee2c0ab38c67b2ce159de1cb95e30a4a3f12b3ac6310c721c2cb15567385923ca2b38c7692cb159be2c785250ba559b61f481ceacd70f9ca474c0b8992302ab34cb110622310a401c25f10b216c4a608802accf2b8c1888b48accb2fa458a8311188d598e575831117254e8658b8311189101e64229661274201e45ac53a1908a4e84b30c3a3273d4e8603c93a0acbf061c2a0565d82fe228c4c981ab05aa443ab2dc07f28915966422884f074a1f1ab2bc59917c559561cf87c6aca34ccc9fa4c3190c230c2ae0c3dd06620d82834c3e90d8522b6832879f20d10c0e1ee8c6280f35944181819d00f218e431895c7012a1ba426f927f2c562f9a181d6512b8e1ba40ce809500f218e431885fb09be49fc718962b08265704ace842506060064456912704be2f945ee8aed10c617b4a748e04aca73cec21b9064aca301e4b27d51f0d8559362669234ac930fc43c294e3125151b60bf95e4891f51b424756479c8e44fab1dc26d1c3158de0c096272c6b4bdc0d556318f3e5492b13c1812c4d58aeb1582d505923db2b16c24f07113a560bf8e94ac5744fc1638fee999b21846665627882a1dec2a14ccd84ce3332b11c8630bd958760bf81a68dff217c37f561599fa38c2898c66f226148d63379234abef) (ReplayFast.packedGroup 6 0x159a27cc86109f159460a4850aac6f10bc7e55245a48a10bc7f9562782d24e32af9c14d06c12e461938b9107a1521e02d9486abd3010c04754c184d22184267837c883f107c03754bf802a008c066547b880209241c352438dfa490a686c7271a19509e425884f2be550760a495e2a77b16c4a6053a18c6e1af2980d42708714ad6133947aa48f04fc0bb513381d61292893c6332d71440e32b84209efb09248994a5d849229727b9c6312d7116e62dc85a519e93dae34d845a9d2310bc9234e6581d6135a66fc0a7014a096a605c1c708012bce6058af298ff2be4579c4b515e530f603384249807029cb414161a53205840154be1848e52fa5c8c24f07092dc600882ec96030124069802102ed26ce42c85ad27e91d7e124875e934316bca0e48a58b62594445248018dbe5ac2371c74b11ad0ee613181d12c464c1c1dc453d8eb608dc0a993bc89f359fc3bd853c888f449c5d2432b89f234f45c886e32c4e2f8437196bb0dba13e4364832b160205fc2238c030aaa26cc5b887851cca0e3445088e9127a0dcca2982971879111e3718b0102fe099c5f086dd108a3dcc22388012d520e2c9fc8c7e9003099c7b984472c925aa44d0935d18fd0cae3718be110021b6c27c884f073e0cac36a4c919efa0b1c8834be197222f82629c6571ed52e465c884f89883193c3404be18dc6571a5c5c01d0849123e07184b5091d2dc65f28bd517ba5a543ff4b55a56a443a584c81b0d892c0661b8bd706222c0a0b0c161039129d61cc910294d709a425e85ec89f358dc27c4a4d99be30ea400c0790db21b6cb4786e32d9620024d9cb0d17c20c4462048d782fe1df4ab848018db61b6437180792d1e5b249d946ffa67e035402381228dab0e141c18195055513e636a951f13662d6c5ab88610bae01e44f386ff16b227949d986e31692211436a827507fe1bec1c586c916ba235c5a5877d149a5b1419984f916822d344008b54949b2d6c5ab88610bae2d4c9be96ab04c62644b518b3493671b544d98a4d2a3e329a526c9b311ae31640bf8c9f0bae01e453a86ff194629cc9d986e3188e211436a827507fe1bec1c586c910ba293464496c5066613e45f48c6510023242526c85d0eb659ac5d349b38daa1bfc37180791366327446b951f149922c6af488b0949b315436e8c790bba29ac53493b31886211413a83ff0df60e2c3648ca110b22934b62833309f22e2c63088011919297612a8126949b216462a877d0d923214b55899124f60f7463049b3908a1b5413a83ff0df61bfc46b89b3149a1b746344a4d8dfe1b5442286fb04ea0ffc46b89b310c20f5c1c586e300f21b24a8f96c50666293452e90bf16022faa52ec86100f22f5c52e8b7109f2314a580c2672cfe254c43085d70efa42fcb634a5d94a2293c9d94a4d90c24c0485f968b17d526ce43082670716315ca8f83e7194a2f9c5d285b12cba255c9fa48d7908a5abc36a475f84aa049236ac6e32cca1b8cb1386ff0dc601e4422886111ae10041fd825d04de0f5c3af8b5915c6278c59a86dd2d8a0fa45a88b4d16ba12f436a85ec8ebf235c42283fb07ae1004137825d10c2175c37f86e300f2213c3af8b1316022bac36e83f32d8a0fa45848b05162e038c0e887d10b624fd4965895302fe533c581475f8ace235c42283fb07ae1004137824904ba218437f86e300f23a4436e875f072226cc5ca8a4d189e5b141f484bd18965af462d49b390c23a4436d86dd0db20f5c42796c1070a4e841ee832b14ba4ecc25e89b314122954b5ec6d52cfd4e8642796c1070a0fa41958a7927651d7e37f8861108a0fec200825d04de3a4412486e300f2213c63f96c92d961d7cb2c93b29d230f5c5368e911749235e422942d0ace1b8cb5e8c7f04ce0e2c43085d70dc601e4ae386dd072e5b143af8b0116062c1458496d107e605fc0e880e311611d7e03c86e32b8e5b1436e826710c21bfc42588452d925b2cb6693b313421d8c1f488270ebe17049fa844712ae254c46b96cf12564e82b62c84507ba539cb6256d195da597458156cd90c2099c2d893f512ae5b3c5ec83d92d995b3e188965d186d5b3651086d517b1235e5ea807f11ad5b2e525831114495b267708a48ad8b1b6442583d107a60a1419782ed004a4ecab5ec6e32d751d7e42588450b2216bc413875f14b629649d942058b6e0812601cc03187d5aeeb338b40ad6b063c2ae501b829a080a37fc6ff1722406ab26c6ab2c994c0662a8c512602316ab56c66f0f4d1bfe37196ad2036547c422901b0df60e2cb5a86e30d925aecb6296bd0d56130c37f56c7a4f62f62b62cc3706262f5ab61c6930d7d5b06140828507055afe9d787a4ad7b2f6c1898c3a839b097c9fa895712aa228c99881cd034d5aee5f58313189153be2db8bab07b20744a7756b98c9e19f2b5bcbe50626310ab5ad01b108a5abab59c66f0f495ac634986c0ad5f0e5c37d56ad988e0c4c5f4501b8dc6406a706c6e51c195aae42c874b0f455aa62d581530bce4fac0d256a7802e009406956a583be58a2b51c8450d924a449ae8b4d24f62d7227cc84b109e13e43b18742ad43101c2018a652bc62942b4fc3e907f55a764f289e70c315a6e5398a750c31297652e8a5f0c315a665348a6b0c315a0e10780d2acb30cac1c253ed8086024a881c32b27952dc63bd818104ce17b4a33895705aa)) (q (ReplayFast.packedGroup 6 0x10aca9e8ece86471cbc191577590d20feaaedc62f2bb54fee3fb86250d5d22c613d93fa825b04bc096813111615dce023806101215dc63c6885496f7099403f8b7aac1f02d4b07576f89aa03a495c976780da5d9abb6c3ed10555dae33d86790c315da63c587c680f301e494a5279a4f20ababb3c65f08495d7636f92b92eba0c22bb2c6050bfa1a0a9d5c62d27555d8e132807f2581535ea6b92b8a1eb43d423290e0aec30064076975f855a4ae239cc73d0e722152a7cc3c729f13cae1588f2aaebb03b4177575ba702194c61e806d25715d6632a82acaeaf1f14a0557558e661cc442a56ad8ef65ab23c3c7890f0e1862ba9c86d074a4fe2ba8c86b27b21e1c3ac87c6ae9f1384a6c43a18742511aba6c2550951581eb0387b508995d2e43686faa82f505c98e54fd84ca53f2af2c0852bc95d2643483a526d95a7e43483a52d3d5d164319744ae8f1154255574584d2134c2f6574387d652caba0c55100d6109a2dfc86f0dba135407592950e3a570c95645218a424b4cb7485beab3b18ac4a887271579544e1f19512a3434684ace82cd058243fab9fc65b10a958de751867ca42758dc90941dda86e0c34374910282bf059c0af93d504b60774a38573da4ba00ac9ea806106195cee938852323bd5ce615882c522c15aee140830e80cf019c21148db90be5aea17fc5dd07e61b5c46d82fe983b307487357378c0e19f2b9ac6d112c92e2e3058b8aae67181c61e5707ae0e475429190a2aaf717ecabd56fd8122017403184a8a3434684b7e9114ae6316743a5926eae5f109c03392acae5b018c048572b886e3e92611cc230cde30828e5d1cb0a3242928e4d1c90a32428ab94c6950d7d5c9e1f383a31a755c9642588410e315af642f84cd2d792c7e59884c7163d5c8e42588410e395c8633d8679265d4b0e435871e82bb18bc28c81332585055e0ae800502ad5c7e3298680ae3b0b1cb8b558b84964ae2554c86304c62aa284dc64f2b1530960fd81ff2135307621690d097132e24612859718392e262d58b888e0319cc380571ba53236bab8cc27102d22fdc11156c5a07611a48dd5021a0425b14215920ea2e70ae41699172ab3f1894acf5377806e4ddab79c62f2de55bb610e96ec9ee71c247b956598f22596274ac3911d29515e36b9456ae2f18a49704a758f2229d2b42c7d92d09492e3cb924aaa53197ca94522b8d3648aa281c1930a0512262ee8488916f09f445b54a389a2528aa57c17f295d5b4642588450c9e5b7cb6888249ec7018c7b1519ba3364682b68c76d2da15b26b649622ab3b455c15991208cb31964ace4d039a063032b8ac49719f95b7e38496dea33710b48cd56fd856e453a82fc47308ea118482f54f397ca2f745eb8be9168253cc5f34c5f98be5bf2b89c015003a024ab88c06319f94a060d9825aa263011cb844d15852e44c2257d281098212bc68a570f8cae126c3b2570d88225c2e2dd96e9929a241a82cc46520b15a8e2d185af1a3d49c6938851921f5473eb7496a3239d5c2631c80d4ae0f147c28e90a8adfb44748e182b722a559eeb7e967b059e0ad48ba56e78cb20aa29fdc69127f62662381c8630e055446a8896e6ae073e648d082c3229d2f46b818bd0ae0b2f5c5f28b4128922fa2b81cfa9059e448ab80c08503555bfe28e84109e6f3cdc2168f40a49b10dc217924caabb028caae53d7a7ae584ab7ecf7f1ede0adc7fc4b898b262e22b7dc27507d24e1ab7cc05b27d159ee8a082c322115446b43967b2a215bde3159144a177430428b90baa2170b2c7bb4f7186ca0dd41b14f61a2165bbc7b88f6105823d9ab77d6ef059a0acc7c056efadde3f1a885d6f705ae0afc165910aadef5bd488082c3225d5bd616782b522c15bce313862122855bc632c82aaaddf0adc7bd52478a52491a90dc5230a32486a7dac7250e4e3ed27abd6ef1eae145c7af56ef8a4614647fb56ed809214b492356e7a7fe3e9cb738f64a7ff5bb49ff90feaddb0b3c15a9156add73e9c1668f64add3148c8e755a580265692b73c2cf056e3ddab72c7250ea95b463b386829f3b5b4421a842b1f395b8e7bb8f6505663e62b6bc76f2dad5b861cc818d27755b7e32786310d015b76af18564adb35b64b6dcfa1086e470ab6cc433086a3e9ab6bc7670acd297652e8be1024e386461e4bf597ea3e9c2168f9c97eb10dc5fa56778ace15740c785528ec3212c4228825039e1d849d94aa1acee13042668aa0acef2a742618ad48dc31b8498d9132947728ec2668a3e9a0719d43398d029f1f59dc7c884331f1d59de21a9676adab5b547eb84331fa15b5621b8435246545b602b805522d959463a09650ada73f6421b923aada33e8421791aead9f466c2178f98ad9b46cc2178fa88dcf4a043738c7aa36346c4b65d1af085a470ab64c86315c951861319460a9d353a465a56c78b32338ab5ad6b503915b16219902091af0e4446b56bdac4619bc57256bb8cde1c12b55c51721d95aa60e985991a7140fe81d879f207d0dbe3be836ea36310cc8d856a38a2e42828d8c42b23615a5631886c0a0a710bc82947038e06179a9b6c7670f8d4c1e7f09307295113ee27d85d2934309a44d042a3a6da11ec15149a1817a2682822d04501fe3f0a14fc05b053d5a3e2998566a63f216498f568b8d56335ab3fc2692cfd5a0e4c487fc85230a442f556658b86) (q (ReplayFast.packedGroup 6 0x15f42bf95491a1e2b0424e849b098a2cbc3908f0327c256362618d28a7c3176c2eb8ac1005a17549f087872c054f862198ded0aca56349f047218ca643a412d82710aca1e1c39053e18bae176c2628b2f0baa12b423984351aea35c496893e10f5e1592aa4c60508a61082a5fc45b0bb2176c2eb8d249e2317642eb874d8dba132e67a84c31a59116e22d979f09963c44059845c8997116c202802d1bda17742ec85d50bae12b4124824b1596344c2658b1f0952152c20e84350e9a347c29185171ad2376c0de8215297d1d362eb845b0bb2092c2ee8d13095a09242658b1f09521074bcf802d0a661554341874ca57f20f411a824110664afaa5fc5cd269a159a58fc84f0936154a265c45b0bba17642eb8d13049612b42a2852509521b746968cf50b96132c1368b1e9e233c442a4979f0baa096c0578eb0a5bb153424e825a9e2337b422d979f0bb2175c98d845d015e3c446d2847519e93c46315851708c624dc4848f1108ea00ec2084f118baa096c2a6842b1b351d362198ded1e06379428b8463126e24249698475263636b2281c4351ae1116e22d8ded005a5e7c2be84050baa175c281850f0a66155c2aa85c30b823c4423189371212552496e96b9297e2a74bd0874ca97f175423984751bd235f4968854b2f423c84a5f56b9a5ba1014bcf8ded005a116c28185330aae15542e0850f1e22118c49b89092a92170c9698475085610d4a058f211b36554c6ae52dd9bda140c2878f1108c624dc48485c30a66116c219979f0baa37949698475085610d46d68ec71ae2153496e5549886600b46f684ad0d7a2a84aa48f1b1bca11cc96955498cfa5ae4bd0974c9e23140c2aa855708b615f42bb8433005a12b47818f112a9219f4b5c974d8ca65d32aa4cf110baa1d32788c54b08563afa3a6c6dd10de2152281c45b08aa37b401684332f3e15fc2be85770e9a148c28b8ddb1e06140c78385d708e631c2281c4050baa175caa48da508ea2a74bd092d10d7a205475188550c32126c281855304925314a8f93551ad11d3622d802d08665e7c20285d50bae339455c84730e9a585c78d474d805a1014bcf85d715723394239845b0aee17543a696171e0d1d3601684052f3e175c55c97a11bda339423a847308b615f4231893b113e5e946d8874d0ba607bc10e8de9007e4b3a3a6c5d719ca11d42398db108c624c44c287250c5615dc2ea87e91e221d343cd84350ace59dc6ba818f25b95e9601685d715725e8467285d525a25e762618d2088b737b401684332f3e15f42bb84050bba17542eb845b26525e74011847308ea36c46d68da52f42145c96886bd0b82342abd1c015004e05dabd0c6510f1e1862ba6d74d2acd5e7ebcd84530bba175c63c579d8bba175c66e579b8bb2175c64a57998a8a14942bb8eb10c1a1412bcbc54519dd5e564a785bcaf27383425184a9015603cc01557918d2e186249cc93913154e6e6d2939b1b3634fc30395388d2317742ec80a30d221142bc7c5db0bae3232b0bc6c10d8a1b7443387d910aa1e3cb0b578d8e4a118c4988985107d5e2e0e39786af13151468e5787808e024abbcc01b02ed5dde46193f2805b00b46f655d980925de2a27c5dd0bb25ddaa04c21d289d4e6e6d28d7d2272366a958c52d273535ce29695d88c3717642eb978888c717642ed872509d900b630186010bfa186c2fd85d90baa176c2318435086610ac6b88ec70eca43a403195350a8a3c0c28b872509da24dc484958d2f0e03aca04841125a600b401d8de51b5a35cc958540988ea11c42308dad1e1e3b7ca04857f263556362ed87250bb2145c276893b113e06740de8de5007e5632bc3d5e9011e36b401684750821502608b8e18a5bb010c98d849d015615fc96e825a9c2317642ed87250a26502470884eca81317642eb87f50a2616ea701c0ab005535ce0538cdf25aa045caf444638c6210d42158d732f0e18d42ff85fb0bb2175c2318d471aba01046dc8d69227215146a184270a464b4c00d8909270a253c29297891ad936e62ec85db1c05118e31a85d90bb636e46fb804108c63afc701c5170e4a50249b24463808217fc2fe861b1c06366ca8b954f08c6143c28e85231d6e3b0caec8dce9c0717642eb8e0326ca240c484890f129e5e0c75b953b1d865e263fa85ba9c0714742918ec31b9e06f4b764db98c6a17ec75795350a8a36e470197890a4654f46ed5789808217eca9a854500c64d9448688c312fe4e0c6ed4db980c6180c300861b0bb217542ed85170e4a13b449b8bbd1212104496989a5005a01046dc8d811bf606f4055849d011e4ac6015811725615e1e31a86310c3617ec2ec85db1d96383c6ba95350082151478385170e4a1044a04d40909d935ce30186010bfa17ec23a847308c236c47658d751dc64ca424e804300c643a498d80ab005635cc0e18117011d37b66f69787086611cc78f86311e455e1e6f685d5086a10cc215847508e211cc2308d791e3e3b3c6da8f171e463b9c3298eaf093654d434b95550a9615f442a92d1102a1af2bc2c0a501564ab2bc1c5dd0bb21a342245781859a4b12bbbc09f089537b6bbb8ded007e10d4219842b1af23c7c767865300c654d42a28f0b0a325df449b89090822186c3178e13008e1a0c2ac8092aeff07ec2de577d8bb2176c09984eeaef705cc06957798436507abbbc4351af2) (ReplayFast.packedGroup 6 0x140431b86330e2e2c8a5e3c5530b02128a252c96d25c51286013802d0942534c01384a1005a1b7471e449b87160ff2013c409004e12b401684a50a8a152c24d92ad178e1ee42ea84331e06144442a857d1e1d2f1e2eb9309198a00b42878567178e3a340f094ef84d625aa746c5d71a02143c5dc85d30b6e0f6477f8ea90a320d5c6f04bc78baa1f6442a449b8a1e009c2528545095a212c36e849b2bfa2f1ca2a44a5805a12b425284a91d1a534e3dc8deca97f180c30a8772997f11c465f4f1187224a7a694c5d508e221542be8cbf88e63c4a013c4ad004e3c449564027880a32fc256850f005a34a42858545004e12a470693e18c6637b2893c6330ee5426e372841d09513a3601686dd093638f68938ded88664f82695c20b02ed34a62878cbf1a52159c0168cbf0bae176456584ad031e2c7c254841d15b6152c20285d510aa1a7430c86331a5534a601685d90bae12b43dc8acb1a5212a420e8adb1a571c5c2654d29959610143b48e0c997f00b465f875d005a1cd42ea952d031e346658f9754997f12b425392ad0dba00b42ff909b0bb2175c696802d0e6a1cdc39184c3086617642ed8edf1cf23c0c09b84f5126a2484bc18691289e3c6c71e950d1b592cbe67a84c3257634b256dc4050c6e5e423a6c02d0c6e11cc2308ee283cb0794015445584a212742c7402d895a11542ee85d90bae00b4689874d15834ab455dc0eb1662131467a474d8bae00b42ec85dd0e9a344a550c4a3094a213c52ec2550aa51d0e128858e805b346422a874315821b74203802d14ba52fc55097a094bb115468c874315821b743728abb0a1e176c2eb84ad0a8a54e42af8d2909a22cbc1388a5c9583176c2eb84ad255a128c07585452f251d0e3a18d1908aa00b42eb84ad15824c642018cbf255a4d541288adb19971f642c74cbf88aa212cafe84ad1a32515436e8abb0a1e2f1e2e9951f16452b0625685db0bae34ac3ec858f19de094426192ad0dba34a23a1cd191576143c22a802d046a176c2eb84ad197e4afc6f68ac3158215742af8ccb074e3a34427884b0dca1b7470695fd0b1e34a43a18bc7049e09442688321094a2cbca779535029a4eea746d2ad09460944079858f084e212442086530f8d37b622a8cbf095a00b468c85d72632100c6f692ad26aa03acbd34ded805a2aec68c8ded095a10cc22a8e8d197e212cafe850f2a4532fe2568ded005a10cc22a8abb1a323a343f4850f0bae101c65f854509fe128c89986dd1c1a27442688ad4997f176c2eb84ad197e128c89986dd165e13446944cbf8bae176c2ae855f0a124f3465f83a7286e534c3298e791d260da471254d38abe15741d395392e82589c2e94e8d8a1e08d42ed85d728625524a2a8407299a1514a1b8653158215742af8ccb2a725d0428087af074e0e84b13858d274632fc5e3814d0b6e53bc74683691c41533625184a510965332a2ac5870b12212ca6952bf83d6515268ccabb16fb17742eb840919b92aee22a85dd0bb6175cbd28b7d1576343c6858d191a5f13dc2e0961e95775dec5be8455005a175c55d85570aaa34ba55dc4ad15722aec9aa86dd1a4134be256802d08aa2df4bd285d70ace467c69792ad09460944201858926aa170456d4d2f96fa467c2b397a508aa10cc01685d50bae211442586dd0b0e58dc2e096171a012df622a8433005a17742ec85d50bb6175c2568d251a26347c2ab855516fa34bc95f92ad108a212c36e832b2c6e397abd2c4330bb2175cbbd97a51a3e155c2aa8b7d1a5e1c8461352bf8bae17642ee8d13049603ac59884d1010234b495f838b22d55e96bbd84330bba175cbd28d0b0aae15545b78d170e42305abd2c4ad005a1154bbd85d72f4a4ab425180eb08064d54bd3c9d1098a2a72bd2c02d08aa5dec3f484331bda17642ea884510961b74bd2855509ee58dc76f8f0308c65b0c5de8f1aaf4b1b742eb8d219a42130c67257a189fe3832bbdc5db0bae12b422a85dd1a1e5dec95680eb2f272cbc2628ceeaef7176c2eb85dd1a1e1b7469484c319dd585e2308edea6ab128c9568545083a0944280858ea633509c25145018fba1f8430c445b8dba4ab222ad31908b610cc6f685d708aa3c3c238851d0a01115601684052632175cb0b845b086637b4256979308aa5e82280d77b19c911562ee85d719ba176467a8455153a4c6422d8405005a37b42ea84ad0a8a14042c184f709fe339470685230a3a12a46f08da9049603ac9aa94c51ad95e4e2ee85d719ba176467a8a9d2f4a151428084f709fe3394bc985230a3a01246f057a58bae5e86bd08ce50a2e147477f57a18bae5dee2ab855516ce33fc3908c10ac2f11c4b0b45138c5a144c3fc96e4ac2f116c98c8405005a37b423984751e2636a434b80ab2aaa4ca4bd084e32c2e14e4024977aaf43555434b845b263200b42ea8eff0a8e160496886c0ac2f17542eb85171572585a98cc5d70bb64c64bcfcd1d081233ba98cd74d0bb2175c2ed8d2508a62b04677845b080a10cc01684ad297e131459793190c32194c2388f0ea633181c98c953517c15d362ed85d70bba343a390c0850e415ae607584a8ac0715146e755498a3a3c3a390c393257d116e22d8721297f17742ed85d719de343c26184c51a523c8459753e188563b1a390c45b0bb6175c677845b080a10cc01685dd0baa176c2eb94bf0aee)))) (q (q (ReplayFast.packedGroup 6 0x442e392813329bd043e288810e846709b4113410f8c5e2ce2084c1090466043a4a2c3f102fe22ca2b9c5eb128a15ca85dc2bf05861e9a84dc86f07f5268626489a0a0df09d42404f1990b65a2a78ac86f0df53c461cb83f89e03203442a4ef1a9ea0dca76ec39724953b1615982b51f313a36885914e9ce315e42824e3d90b238f272ed21b217538f614b932c9c772dfc34149f1aca2578a4f7c9f113de00aa711c67105b50c8e09b83229c1311d423e926a9c071a5c22e4ded9092154a6f1d4bf06b932ae2398caa9b57189c310862b24ed35be31096f68cff182c301867e9a9b184430186bc9a5b18142fe867c97ef4a645fb825a9a530a0cb5d4d21aa52492a68cc78d0709345e9d987189a1f12447574cbf81fe0302061c03703f2030a65dd183118132ae4d4847508e241ba3ffc7b928490df636b87fe8463218433a838f052e443c1be899104624d42612c86f0d09301634786b4978b309480381fd20612df65d98ceb0b623392594d49b29212a660269344935b26b40068b29153235ba54fc27b013a21c24d6c9ad1c123f7454f4b6f8e221b0a598c2792df12c7e2f085e303d126b64d68a9f965235ba54cc42d04023b124d6c9ad0bc62f1458f49ad9b562ca46b78a9900722cc454f89ad16fa2dbc34086311e2a11f4aa74b6f96622dbc54f4b7d81f236ac12c824d0dda2df478a871102492df623e89a52696243476e888d16d6558c71d49ad935a2c7a5b7c6551cba0ac47114b31965235bc6d580390c5e0a2c460890b15322ed45988edc953321442f1850f15323c64b228f010a3202fc75787b92ced2a6629185171532378a598c9a52c7e3c52597c0a9296d2ca62f085e3086e10bc00681e91d892c7e2f18ef11a2210ac21a800d1d8a3abc6b74acb8a2e2ed49ef96e4904718b441196e4953f00341648e5c8ee304cc28d87638e4a13ca3a6c74d216e145c858474d8a4614648fe4717a2220a2a2eac86f0e31162ea9480f52ecd140e2d8826317fd132e124840088ab098ca1541e98ca610820f2c1e903c900b60218e02804f132c22a85db0bae17740138d0f005a1d1441e8235048220cc25697670a8a175429885570aaa2dbc68b858b0a0601c494f838b0722492c65d458b8bba17642eb8d13180a5d9c5578aad1d5e194c280867d0b16161c5f0975b165232acaaf80811a9a352c17a8d4e8bab009c2eb85dd16fa342a265c5dd0bae009c26585db1a1e155c685802716f9132e2eb80270bba176c687802d0e8a20f411a824110662dbc2658d170ace319c21a8f111975132ea69802c893f5ba42de4455805a18cc2fd80271bda1d9428141eb90d6219c3b94027805a009c3db84cb0ec6211442088430bb6175c256849f19de17540f58545095203ac22a877310ce2c8a22ac5db0bae127c67781eb0a8a2c7a0f5c5d7093e12b4016802710862104422876309961edc2ed8cef0baa339454e8a9f08aa159c38b8453031e127420e86190c66140c0e18daf12d62c8c0f081eb10ce3a3466245d5953a2a7c29384550e2e114c20e87710c31127e01680270996211442084ad093e149c2988455197e114c597449f805a009c3db8763095a127c43387730c6e18cc38d449f805a009c3db84cb0ec617542568acb102658043b9874d0aee15744228843093e1c5a565c4cb004e00b425694d5197e18dc4089518958309d41fc44cb804e17642eb886f09951d8e2eb8ac10bb212b40138843108a00b439a85db1a4a1c5c30685d519ea13142618b311a5a03ac43592ad08ba02cc96e82710ec6159a560cacb004e00b4560860d197e2cbe408886f27412b2e0138841005a1cd45608c051ce2162c127876304a2175c6728cc50f6e159c56588671d192b2e30a86130bfe181c33e8b231b5e140a3b1c76300592b060168531004e176c2eb8ac119de21bcac64455894611549564ac1804e00b439a88451082210c2ea84ad0e2e1154956857f093f204c3db849f0ba51c5e52e84a8893f4b741358566804f00b424f8531005a1c5c01385d719ca2b0436e979c95831754baa4717893e5e3c013802d0bae12b45608acb0a622ae45978e0d26aa114c30c87930e2e426a597c5d7004e00b424f8531095a18dc31993691a412b2e203840508064c62560c49f004e00b42ec85d7157714c468f449faf1e009c01685d90bae12b424f8d1f15962b0455d841d0ec62b6c5974abb8bb2009c2eb849f1a3e00b43b1849f0bb2175c58f8acb159a12b47068abb09512c7e9f0802c9583127c2ec80270bae347c0168763093e2c7c2eb85d915962b347068ac0963f17642eb874d19e92b062eb849f0bb212b4560449faf1e12b424f94550a8a533224fd78f163e094424f87171092151c2c54b1f88a65e3c013802d0bae12b484d8b1f1092212c39987d91a32180c54e86c51a513466202802d0bae186456d8d290ee2339258fc0270bae346458f8cbf19c934662ea802d2f1e3464256909b004e175c56d8b1f1571346639a858b049e346258fd78f0baa12b427b858b049e2c7c42a854b09511c8633a8720978f18dc36244a183d61f941e843a9875209cc1fe4027af1e128401385d90bae2aea281c4330a05128625084ad004e1c5c5e384a308a610143c985d5005a5d54075802d0bae5e9c9f08618978f21242a784548e2f03ac12a85d5095a21545e38403083a00b42eb84ad2f4e) (q (ReplayFast.packedGroup 6 0x53d260dc6992cf20bba5fbc27310de0e742004bf384d659a25f8d43729ba58e25c7c06308060044a958b8f2e592fbe2ac8094873304941cc8b8d845e02521ccc063080604945c694dd050203d4a1b8781147e503c5c783992cf25d3a5c6c12500c61094bb38cfd0c0a2e3418480ed0746566464c4b8f84e2022c4b581c701625e949e54b8da9ba33f41864b8b90aa16045134b89902a202c42a4b7584ea4c92092c125012a571c51dc86f1815289e39c850a90f71c7438f84398ca64efa092c32b00c610e49f68125087221ec8378a3b06564a5403884130baa2f9c5f48b41099a099c5134a3ba0de0cac43d80630872024c02393ed252a54a403884131476443413a85d516ea525c18986f910c6099cbda4b758826328c5ac8e8710c2099c64797b30a9a12b425a8ef51c3231ea51dc439065628ea51fc65b0f2e54d251dc06327da0496092865b0a9654d2092c275040228ec5ba8a3f0bf61d94075812509aa1b0a5bac2012f5221bc3614a3f8d8a28ee4348f0126b521ee03184390126011c9f6929520de01c42098be510f60cac51d84ad1886327c63c8675125928ee621831328ee327243dd529203e03ac43d8275024921ee248910508d231c237ec80d16fd10e651f8c43147e21ec37e80eb011609c410080710826100c21c8a49099a28ec5c98bf707ce031cb8c4439aa524bbc51f887b0872022c94a86752f7203542fd951f074654d46588ac122f21d2c2ab8cac9487210c37d4a3f88720c4c43d92ef01164a54a9486752f7203542fd83a32a6a492c62b838f052e458248dc39d276108c63be823090f74bbc8378ca320de10e41898c46887341bc5f48be525de1bf443d8119095a03ac045827117ce2184100806300e2104c201866f147610e448d89590bca16445c18a3f144652aa51fd2d5044928ee1318a2790c619bc980487b8dfa03ac13880630806049443d84270cae4ab48bb860b0c0a03acb7b845c90f7063c13886fd01d60494977929520de54a410080630806289c43d85fd0c06337c6d78c0b108a5d6a513c27101d625ac0e5818f024a337c05b808b147636bca55802b03c6071c2ab8c0b1582215c422886907ae4ab4aaa955f147e2dd45134a3f971a30aca358c28944f1334ad98bf090f7063c13886fd01d60494977808b252a41bc10080630806337c43d8143005628fc5218a270cde3c1243dc27112d6072c04580d5024a02dc0ce9383038e155c6058ac110ae21a41eb820d10f62dd65ba8c230cde2e3461585ab08a92dd66168c35171e098c452487ba27e49940ae90e68dfb54a4837929525de58e403184250bf6181437e811501ca100c5c5808b17f62dd4128818f17ca21ec9c181c70a8a2b040a58bef05e22e225f7c3c117132f9c5f48bd50cde3be243dc4cd10f51bf60318425252a54a437e85fb16eb022c06a97b88dfb018c21286070bf658e40c78b8b25de022c138929520de104c201896b1b5e52ac9c181c70a8a155c605885710d21dcc2e686fd16ea30b46138c2f2e62307a5bacb8917dd1bf643d8b750dfa5cea5f7c5e512a624ac5f78e5d2e7649bc3cf8bf328ae306a496c92d28ad4bbe94a820100c6100cbd597b7022a13549778b8b2c72109432d860710de4f7442a9305101a345a982c18f011609c442a896b1b5e2324bd89304af73071c81357b7af564a54a3b57b5af66311a5f7cc1528ae2fbabd9c67526012efe2ca85af0b4e2efab8dc0eb09aa0492b7bc08b2e354a5683786850ca63abcbd5868309aa21bc94a555198762f6c1898c72a88716c41319442a25f196c3c59534878f1a7c1e382f0a04f5bdcaa8912ea03f409c158901ea04f409c1649016af6325ac42a81e711915ebe5ed840917bd5eb62c08538af571b74b8857a98d261a5442a57a782fe0e446194bfd81c61b5c5fe5177808600840119176af4b05140155791af220ffabd0c24904aa52341ff579d8dbe5be2bc9c8430801488e3498699285d3daea6e8f6b24455d6e22e92ac87ef53e41fb8854a4471adc184517780c6100c015802d2eb5450ea6e86b687a721041e948c790d2231a815c2f52055382670490711c1211cc832510da2860af4164910ca287450c1589176a2f30d1c1aa91790572488ab36c6992cd945c604f80c0a20b441416482b122e1441689e82bd2209407e15e901eaf23092c186578f9d1e033abbdc3e726e55d6e05292acae831c9c192512fadee440415e912eae731c6c19586c52df3219c38f56f785925ce2b5dc2bd22bd5a2e421884f0e3d57161d695c505c559b669382eb015a0c32b1ac1812c6a24ba743c39303023a1c497564581d20c32b0bc0eb0dba1354956544b8d32370248cc4cd2c46255c48c944aa82f19cc43184cd282d512e266944aac230cac38c558dab1a2bb40428ae2ab1b020c0408b40aafb1e5cb3655498aee5942a91c34f06864b6aa7ac25b070a04740e08094a97f1174a5f9610a9bf1a742be845ca9ab1244bb354d38cf61e1aa5fd60f281e1162a4cc0af092a1162a2ac6070bfe19f2a15c57f0416172a9f0c2ad26fe01941855369892210929aac5770a150e863c683a0a6a305fcabe8e94924b1ad44929366a65b07441ec8206875321b41d453198a3a2ce296ec5770a5d0a6e46f82790e4e04c44b08871053633da605c27318154a7e2f09498a43733e419851838bfe1af2888c6370d81) (ReplayFast.packedGroup 6 0x283c54a826703a627dc12e895505e24cc44c49091040623446364f01880a0c1486e885d0e8a009430783d913ba287412e82670bd20bc44aa909113120eb463690b308ce0d0caa7907a9a3321742018405080e4afca708587048e093c42488410aa63c041ec89dd143a34645094f0190ba2a5c4f68a931a331dec0c08267093655c2665c0eb095531b63fe87d10f9e2a525fbc16f07460d6a5c7c43d26c52dee12e8a7a96bf0ad41588f96967718bc5da4add84a62152245c0410c5e1194aee848a95b318bc14443838f1a0e0a56bc137064b0eb419292a126cd2b1648e844c894b266423392a909492b0e2ed85d909e90e563cd8394955718bc59d4107899209a40834a8f90ba22924fdc86d07f5225634684670d610a7e326829e906f2a3caf18ac88c2f409c8d0456f880a101c66543c1880610145f8439d873a276c1e083f8860b345c56e8a1e84bb08bc12e83050ade185a1efc3df171d15be1b389c31962007c30488950ade59ac5088a1f143212f442e82ad14064ae441b824b13ba0e8c8b5483780fe0e34a39456f93f628244e1859107ce5d4c0bf8265033a0fc41b38cb1003e18242018405080e4dcc9478ad90716210c4208845055a57f4bd0830d0aa6035c56185d722f217ac4a989591256220494e856f1482596c56f456f955628cc51b8a39148a50e42b788369557099403f8c6c93f7270c2c88cb114125d4c72e89f313fa27fc36789fb13c20c5c5af48959e3a2aac9ae889513b92aae1f48869003e182494283fe912b270c2c88cb107d221a45fb83fe8c2f0c1412e89c30b22346444a886907d2185c65883971e022fdc1fe48959962100c20388952bc60e5c7808aab14362904562975327f201fc0c08adf10ae0e4c56b917928cd2aae6589017221a28445558a332ea62dec55a510da02e4434bbd8a02a21b0994788501790ae216c9fc8a1e9e230c5c06d86cf29452fde132826f1422280c50c8a1b01b601fc8bc886317ee17aa780c397004a183c36f909b22d60f741258f00912b09946588a0d150a2a3c137975307ce2a3442c8a2d00fe225445d8a8a912b036c25f86cf062e19c444a4d19860a346450689eb1cbb0f9c1d1937296bf19c45af4d19860a1afc5044c0986f60ab230bd35d14190c1612e83050c2d2fde18b940093b709cc1ce818d2f260e123a1c405080e074c0e88a67257e295230bc9c303de009400b80cb0b22185c05e8a5a8c2f28949e88cb114be036c53c82610c26180430786090e860c5c5389699097a2174148807f05760b1c4f3901717ee185a3a1ccb114be29e430986010c1e1824a849698860b09744e181ef060a32c4304860f0c02184cb4c8a7110d209842c88a25062e0fa49ee91790c261804307860914be29c4b4e8a2501b653449ac4305804a183c182916b2136092c1f082ef28210c1643480250c1e101420389db07fe0f8440782ef060a1d0ca0849db8dbe092c126910d257221541bd8616939f091c1fe49bb90c2179235fc26f07ce3c4212ec6bf1a32397412e8bf70806101cb6e425d938e097468c89d91cba4d7478289bb139e0fa44e9886110de22ec9ee824b13724ae414a8c0913ed09764e38d1913b239744e9886f13b64a54a4788bb27ba26ec12e824b13724c7c95c8957052a23ac66152959cba0f7430786172eb934661d28e5d1a32007c304916b250b092cbaf4d1990de1b7c309860f073e1e349928a3f048e0924125824d29c23464a08885507d20f043f351cd87d25dd272eccb1003e180430480170806137c04886811c611afe72e935d0d7d2b668e68ad910c62b7a8e6c85f10c22b5a561ca3d15b22b5c4fd8ac30ce25d8a35fd77b17de184c00f80250c1e182435f86df10de4a4417787e72eba0c2c156837b27cd1afe53c8a7117de2894300860f0d7e0c5c8e692838d56296a8e6c405080e46f48e6928323a50fae13783eb270d2b3e5208acf15ae165cb3d516188ce494272ec025002e033472e4adda2c22b7292eca390b3228f28bcc4bd09a62aca8bbca0d2bc6284a8b0c59915a52dee3388b7aa21b0094307884b0fb63c06177830a9cbb3974300860f1e023c143608869003e1824886830507c23a1c84d88bb2be2562a182c029003e009430786092eba0bbc0f682ad2822092c12c825508020dec182510d804a183c3ed880d05de3be445d4f05880a101cb0f4f018c02183c3624e5d880a397277cc24b28213a1e43483e129ce4e2272ec2a314b5345e68b85a50b622b3268bca190b2e285a67ec0bd2659335e1ec8cd699631ba46584831882a20c4a294cb18806101407a84aa995b093c1248226986b100c20286dd0955308e30986010c1e1824b4c4bf18dba128a5f7c1e129c120b607a882c971f4a149474b6d84d605a41134acb8c562b2a51fc39f07f521ee1cf878d070a092499247038bf6181c33c8d1683b7076c0b182268cb709bc5b64399898e1aac381420184ce4c7c4778e94824b080409283992f562fc432d887b10d621545c793c717dd21ee09283992f5628fcbb7886f10f528fe092865b012a070c611465b8cb628fc3b28c2f8f025372611c12507320804bd58c2300c60244008886f11760fdc2004c29acf25362613c26b2a292e3e3c08a3f2f56308c34f97ab18462fc492e820108062e3a611d315183f162c1854b8f8b16197c3c08199171e0bbc9fe83c90796))) (q (ReplayFast.packedGroup 6 0x4fd44ab88a30806101c9ab884307f20e2c1cb81a7170205e40bf8553150d05ee53c812f018a00a400f8025002e27fc4f785b110ba098c9fa8955266207bc202840702f626e467e80bd13da4afc4fc85cf03a6406c29c417b84c6100c202817b13e632c4790913313d227f425686d10d5648d20bdc5b110ba098c9fa895513124cc44a98943125623cc202840709622e3c4fc92bf13da0f6499694a919ae3c6416e846f13fa32d4a1489e8825f184c300860f0c125a7453c885d018a175c2018405080e099c0978a1d02e614e42c885c327ea2a8c568895712a6228c4959593158e05ec55a819f186a12ac56f86c906560e620cfc403080e578c546817f07e2035c125825501d622042a989d903b2210c97a8a9707c6126a0bdc4c124fa097453f412f84ce29e442e80c50bae100c2028407025e2284451893d12ae52949fa84ad0b2214e40b9864b1a2e4afca708587299a283c1278849142249ec2a98487125e284a097ca79018a100c20396dd025e0e2c1c8977b141904be133885d0bae143c2018407033e14e42c893f512ae254c4c9812f12865e9c0d58a0d136a05e411b823f030205ec2e18a8715062a242a987cf286a501c3ba8965088606843d187a70c8213c43a48cb2833f05340b981a702fe2832097c26710ba175c20388eb025e06840cf817f0efa3a54af38cc3034e1e8c13e81310c3e0b0c3228055029a00c49678539112e164446288df12c24fd471c82fb12a61b4c93d419f90ba04bc0d0893f0a1e101c50681730a7216442e18a831512067c099803102b6225c49884f103af24bc218967c83431ca43a387a2833f099c42e93f512a6250c2018405080e069c5c08179046e2a1ca1a8553087a213c5428081095603ac4e3412f91d6099c2018407025e069c0bf8a0d02e610bc869412f84ce21742eb850f080e053401885390b224fd44a9895f034204bc0ad889711be0bc40cf81d903ae0bec4da807710e10bee3be8e952e821e8a178c405080e4afc2e18a0f135e28340ea8b61198506864a185910062143c2028407280e067c95f85c3141e192c506927b0f4e3a544a28cc305f61904098805305860a740ad889d1199067e5448183886e579a062c745018a2804570826710c2067c2988bef15a6060c9fa8595154d060e4ab899303060e2cbbd419f818a2b845008745143e14c412e8a81033e265c0c18393148d067e430826708061014203895b13ee529456984ad29c2161ca6681cb049e212455b92970aa60604564418390c2100c20387a31a6a1df441b40c584ba03141788531080a101c0c18587060a101c20285870a1e21743a285d709e60f5c0cf884310de06844ff89f913ba27a44fe87cf13ee0f641f986d112a625943bd877d0f9627aa0d0c86f07ae101c202858710ba175c13393f512a625544c4848907b207cc0d08ad115be1f3c3fe86ab1545068613393f512ae264c4378843034234d43d287a30efa1f2c3378a8a8f97100c20395e3072e2e4454941a190860e2c1c881a10f9629f45c88a7a8f97210c1f992cb01ae038c9448a9117222a12244ca1d1416285c50d864b07e61f3cb9a419f94121d1427989e707ae21740f993572732067c24489bf145203641f992ca89134e640cf826727ea255c451848914fe27141c9807f035512261f9826727ea255c4c987452732067c96580d701b2038c4ec89cd07261e9461a867113ad067e0a68025002e067c0668f268307060ca70830513ce1d143e4848907ae210430986010c1e1824b4d885d0e8a099c9fa895713261f2ca4187a28f971dec3be96a08c97100c203877b0efa45da0c1c84b0f92212442e85d70806101420381cb049e09442a984ab030616c44ee8a1d1416284c508826707e606043bd86468307091c42087c90e8a12241eb801f0c120ff41a78397055e4d5c45d9399264659ec52289e1137e280c5148267263e060c1ec8a2e830726c42028407257e060c56746478dae5722279c405080e12243e487d10f9e1f2c2c38a9515a2285c4fc83dd1006053c9169237177a13ca178c0c50e8a14c45f7864717de053442e86130c0200943078609002e100cb4e8a6704ce1f3c9fa8bff12aa0f5c4c4822b0ffa4a0c0678a5b14e23c841368a5f044e10f425881cb0ae503163a2850f0a6203145f781730c962344864835505e123465f786468fdf2afcaf18a888e5b5a0c4aa464b8c962fbc012860f080a101c533859721da4374859872f15ae424412e82ec8c972fbc3a2834305e1191e2cb85ad15350bc642e86130c02183c30484052d3a299c13387cf0b2e4fd486e907b12aa553c4c484670ff903163a2850f080e14d406283d7067e0d2c178830521da42cc09b84890f9e588439644898a062ffc13389dc85e321742018405080e53842c3824f10921f242a983850a06284c50689dd143a06043bd839104ce55c2062c85d0806101420380c5218a430c6e590c7219216c468b89dd29c2161c13381cb049e094442487c91096154c2558a1309122842062c85d0e8a175c2018405080e346418290ed21ba435417883ab0c8e277450b82670f9e4fd44a98955131203143fe46478806435420290dd080e43b442e87450bae098c9fa895312aa262406287fd0f9e299a062cddf0fde1a3431384672a9e41ec1a190b304fa0314323864b12c90bc6182885d0e8a00943078f0113da) (q (ReplayFast.packedGroup 6 0x1ba469444a58c06182c34043eb8ede0fac78e97a2891f05bc1b0448984c64c7a1e8c84910860f744e783d0880f218488744058efa05fc45188eb1326069c74a87a3029a2f4a201c545286d0f4e01f862b25250f1e0759504878359f45b2892e875f1eb43db885486fb1c2c389975486e318bc310912085e321ac3e2871e85230a44238846123710a468db84652381097600b87df0fc65daa0eacfb51f7a1cbc7fb41cb8c9a2cc20c3cbc52791060e13185af099202f414841358b1e16243ec85d280f706643cb9566805340d423e91bc804b18c435e401f885e10b47eb40179846005c0148025003e097452586d1074a5d4cb7d8a25141229e433983130c1d007e12e801e804b005c26684d10bca274a00fc01710c6292c4e186d101b20c5413494a31449005e00b802513ae00a4436801e804b270c014886b003f1bac014401781f204d403d801f091200a400b8403012200940c181870f8a2fd20c3c3d31f31060e1888b7a804b00941d28028804b01ec00b801f01f202440c181350912182415683d3005218040128403080a3dec6ab8fbf1f820a5c2168fc70f721a04386871124261efc7e4862b094a09747c383c72135060e1e98029080638c43e284cb1f7d04d603d801f091218241568a41145a04d44df8183095a12e41e08a3283070f4c27289e102fe53f413288a312ae28f41e996490bce291c2c8935d1e0a49745014135a78e28a409a89e102fe100c7908a3301c61b5c2ee83f107a600a451e8c3304ce12d424796491142228c51b8a471102255c2aa97430396179c51a856f05e104d62018f2114661b5c0148559146e123c51e407b803e122430482ad0052100c1be85590ab619045208a2d146e28d451e807b1e424f1c5198a290dae123a03dc1870f0a176c1f889b107a6101420389bf106201ec03a8269099e28cc6588c351452035c1288a310b4e179c4ab895312aa24fc47588811312150c2a0818306e20dcc09a864d09ce28e495f858f0ade28bc3e48a47075e075442e927b10fa4bfc36988b48c830df42448641074e00a2320c01f0c120ab4201807107a61d0c15d96ce86fb007c2448609055a0f4c20184050e520df432393c70e861f2c217920b0c96190438886cf14611d0e1e98403085e45721bec72900521f1400f84890c120ab420184350e863c849e38e270f9628cc5168a2914620df451b8555081228d23e5c08513d20a5c4f5474393fa0214520448980520e6c24447298e861ca44f04743810a02044df4647948227f41e9801f0c02182400b840301261a0404286468e53020c4dc46cf88ce4842325c3d3080610d490646479d923efa320c3d3080610bc21b920e891300a4436825d0911132e2158fc289134f3c26584888c271c445fa43d3805234f41e9460f8b622aa21e9c3d313cd139669e802887a713941c583d28bcb100c20284ad096e13348998aae8b2b21949b6456d90da0fec19d887a89e73b1474644e5833a007c3008609002e023c12e93cf27a228941c684e50d025442272c38b005221ac200824909122942258c64d02662cc224dc437230912263c68386890f21749fa43d3ae9600a2178c2f10b2616ac50b42f19432167c566402994b610240148a60858741847b4419f8bba191a062c77d0189060e272965e82f7145c875410b9fbe10b47fc4029833e042c014855714c900a66118403080e1594af18029095a279c0bd8a51294a255c4c988610305068649893d282f7308c20184070aca578c01489e7095a512452840c58cea0e3ca6040298c02182434180290c02183c2019739236100a620184070aca578c61180c5080a394c0d08aa107a621841788029003e009400b817b294a17944fc859513dd05ee43085d705e2100c202840712ae254c4518e3100e205ec4fc89eb058627f44f983f10cde1b3c93292530ada25920bdc2f1080a5e9c5448a8b150a05ec541443d87d2209a1ccc26726550686062951f09c105ee26394a512a624ac5c3843d287214c4929823d2c62495a085cc230732042c26784c11391042e1cc89c310c20e64062959305e21fa4012801704d22cdc4ac929d090e171c29880cd0912219c24d8a6714b628240bd80bd14be30d406b810b0342584224dc86710424f72244c403080a101c72984e11c6238fc0e39021115a1e7c9298acb24c9121e0629593080e1dbc0b7853887a712d42668ab28733547c062430590c227da17dd3eb0bd10bc62e08f048587184c300860f0c12100c203877b0efa27d4af189ea847f099c4d941a18c021824341419f8c26180430786092d35031606286090c021a0c51283a304ba4f3c9e8861682f7100c2028483087a105426c923e825f21bc9fc40c59846101420380c514f204bc0f7817b03424afc2e78539029a067c12e823e8343296c0bd8a79025e09742d8885d04c64fd44aa898912a624ac0f786010c1e101416183d70d8a5a9c82f874314aa292c0d088a519ae3c644e1846f14e2585c65a8a5e858716c442e826327ea25544c4933114aa0f649968cd70d4648c211fc5b110ba098c9fa89552662255c4518403080e076454a823f034e2e040bf87ee847f0f74012860f07160fe41fd82ed048e0f4a0ecc3d92785067e42e85b103a6098c9fa895526620974b5483d7033e068613193f512be175c52583f301b24b2c4a281812d41067e4e1827510ba) (ReplayFast.packedGroup 6 0x3c321f6c7230e4a1c9c9c88e7684a715ac6388827145a16441268253146a28cc1f68a2a946715ac2ef9753146528de6e487c51429196e0b9865a946b2d8c516ca2d104d28ce5d78d06945b211cb934a258086033c426c0190121209e5198a2d14490fb62c8884d108e0fb40b988270ece4e52519c56b0bbe28cc6808cf50b4a2ee2519ca311776165c5db4a318b3216c467d4a2d909a164421e4a258ad6177c51285938b2616acb634593976e164c5d9479d8c1a17fc360456b8f3a11942b54a298bc6135a3ced63f145115ae2b585e308e236ea2b5ca2d10a6211c38f84650bc6177c2b58457145a003423d8da109b204643ce4a2d88ca178c2ef856b08ae11e477284710e223b52515c3ed044d15ae2328a2b0d2e15ac2388ed48ad728ac34b860508ca15ac5168eb8945f003cad74a2d94561c4466c4a2b945211e42328ee49453177c2f1933d08f211ec6d94a258bbe28945e08bb90b362f2a512c5df163a10146724a1f8afa5eb22b7c85d25d10f461cb83d117220e14420856e943b071c8cd4a1b874a5bea046c011003202c404681c125011d763b4875d0c312866437873893cb0e2c78a49c18e4e18943fb868f0eaa261495488df2b8913c60d1910a897f04cc28c84f0888318ac28e84790fea11049b24015944612ec4e0831104fe0a0400a807100fe279425f83a3052e13cc87f40158976288c4e08311002a00741408a19052e3ddc04683a31a7a453c1c78a72943312ec51189c10622005400e827f050212fc527819d072e0234b714a17889a4a9497344e5850a0a0427249e593ca01fc5114a13980a4a94a994a1180d62cca21ec8690ede10f2507c3dd29650bb605a86a105d9283638884d6941703cc0154a0987da07842e28b6c9407546c08f416b8b8607840b54a01aa52129cbb349ff81fe00cc65d971c80030004004815893fb1f6441249f9909e21143e347d78c321f5c33e49f78d3e18624fac6550d01195e32b973e922b193402d82f50836245413b470390c2099c04297b2802f005c38149f3802e534a016c0170059140600b850083cb005c0f249ef802e5cf24f6c017296127ae00b94aa93d3005cb9049e7802e5d423c3c0170f0d057e00b815e93c3005cbb54761802e1d820b0c01702c1277e00b8e0c93bb005c6d749d9802e39824ebc0171c95275600b8bb093a7005c5fd4329802e0ca24e8c01728e1273e00b930e939b005c9b749cb802e53124e4c01727b1271e00b93b2938b005c9b842fd802e0bf24e1c017269926fe00b933a937b005c99749b9802e4a6a4dbc01725311b1e00b86c68057005c0154619802e186230ac7f50bdd184613f82812a22185c0e3827f05025c4ca884603a95a33da25fc6150c0618443058a4f097e5a7245bc1310e4e22da4dac84b0e3d26ce301860b0d05190613186409363098c547460f90c2183a245c51109150e76139839c935f12b4655498385623b124b3c85f2d5925161339416927b0104aed44cb89965bba48dc86d147d234639e8e70919b00e44ae48b58c564c62456c62f1add229643793028c47188cbc048a1815253e243ec0271bad20de0138e549063009c6b24803804e3bca3fec0271ddd1fbe0138e1a8fc7009c73947cb804e3a223d1c0271c6d1e160138dfe8ed7009c6d14743804e3bda394c0271da51b860138eea8daf009c77d46cf804e3aea33fc01705e612ec9ea464b87e2260a323c38d2cb9190642e93bc8c1f0e4485f460984fa52ba300c6e12d7114f6430853c8a87133c9ed44cb85965bd2202c5b52d450faeb4393fe8763097c98f43a987224bd21adc4f321fe445415f8f6480470ea49ae802285f352941c8840512ad032e3e2835c8047008c1d480cb14d20be4434935b0a86288a17cc5d7140e098c142828307524ee452981d109760fcc13f83ad07623c7426589e514e621841ad838b072e293c3be840526a20be44b3435b87520a1413f835d07d60d6a065c3a901964d6c4e040cb9dc212ea011c3a90976008c00a935b1382032c9728a07050640a405e8a588bcb009c752416b84d605ac11344dd807652421d4c28505060ea4a5986010bca29dc42d8609079e1f2426e46098c020ea453b885b0bca52cc52987d109bb12ec51182970da20fcc14084cb09ba19fc53989e50ce21df46618e2529c5179630485e5149d182652784bb0c021b441f98285050255f425f8a2314ee27945298a6310b61f442ed84d114e61dec4b389930ce20e4cb3e44d1850a0a042684601875252cc53745e5850a0a0414183cf079a2124b16456f84920ff2268c39f070512fe142828112350ea62b783a90106288a1d4c015003a0244301860b137a13441d48683097d15be5348a7710ba12ec97284bb1382036413484cf28b9150e00e827f050200549ee911722a20234273c2b51f3512ee5248281050644dc25d44cbaea6132a272c9df276228aa26ec28504fe0e8c78e8bf71bc5132e142827f074a0ea41ad835d0ed65e8a25fc27f0502544225dc4bb1492132c25f84dc897712ec51144bf85020a0c98a44bb94920a0414193151492132c3d484bf09ca12ec4ea84bd15611396301860b04fe0a043408c5e897f29243d4827f05020a0c00a8ad513a20c5c25d829318be4f9469e867e8977292426584bf0976274225fca490996134c25f8aac897712ec4e544d1810602144db44cb81ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367475c82570abe4edc0ce81c70f8e03847608519026610fc4434257801a344406e85e30bc202fcb1c842d1b3a072475c84690c4207d450a803f00e2094c4d6850f0a6214945198ed11d82240c48689090e4a04cc498889f12ee20fc51684bf259e29943a941cb83ea178c2f080bf2c72094c4d685df03963af46ec8a51007e3bf4315852304ae14947768725026609642b2879b27561d4c70089851316011c31a89311216293ca9584bf0ec6104470e841704f2258422c84431da909660e581f51bb2094c4d682570a4a3bb409980bf14a23bf439285230c5600fc2ef85e3033a156c4ce8a2d02b2380444b80470c6a24c452797650d061d8c70e84570c7e09e4b0a8ed484af07d46ec80bf147e294477e85230c5600fc74582570bc221442af93b7033a1e6c8858eed167e39d41c283ed2b7250341b48e1c839702fc51f85e310a609642ef80dd03ea2944207828f085210540e58ee51b6637ac7928b6b007618ac721830b0a7e115c04e824d1e121a2471587250961072e05f8a3f03ea29442078429082a03741478627039600ec23e89a51206243448392a9111a25bc20c8e691a661a3c04e82e12ac60c549714419881e03740fa80bf147e29442f0828f085210540e589a5121225dc486889f08fa553c01d862704a626b422f85f7146a1a3c3a987550f361fdc2ae85650a4a0674242815914c204cc20c445f881e03740fa80bf147e29442f1828f085210540e589a5120e25bc23e86272c161ac20e5c627017e214c12c85df0bc636dc6bf964b1b4200fc5b58d8b061614fc22c868f049a369c04c8d870e4a072a20ac0dd08be119c34684151afe36546db954f1b0629249698d91120e0cec4b793531b311056a34841488bf03746d98deb1e4a11a420a94c725a510a62f18a0c882b11a404f803b0bc657ec060440f817e28fc0fa8a5101ba178c2f096390a1e103c9db84151da2148c6e844158a1e02fc12b85e110a2177c2f184151d3a4e9c6db8def1cd215ac59f93910a0e39fc1c2860d004209f4a06845f1c5e3ba4326805b05720da404f8874882b143c05f82570bc221442ef85e30a46145c51b8d7f1bba105459f93910a0e09f41c2860d02560084a06845f1b7e375402d8369013e180a20cc33b1d4d102e274877f0a810a3e2f180bf1d5e03746ce803b09b2135c07c86ed0e223b3423e89a52696243475c888d16d62a92126c061288107d605f82531bce26b20e4c853108e178cb1f8418830b181c2ff868081bb2de405fc28f030a0e2c12989ad0bc2037429886ad0aba4e743dc814d017e28f46a040dd851e094c4d68259049a178c06e853303ea2c7c6af8a41147a252206ec28f01ba35ec31681850716094c4d682570bc209340e48d450abe159451485250f3635ac3928753131a230c56c82c51aa10a3e06e81850716094c4d68257108e1784126885100660b2c147840b0a1e14cc29281c90aca1e6c3e38b1f14aa18b4214939688171784205855e88531c942178ec0881706141c58253135a095c2ef96270b950a3e5158253135a209c0c2838b14cd037606e828e830b03740c2828f9a9210dc0068b1f096506160c2828f081610a412989ad0bc210dc217855d0aca00342988525033a2c7c52a8ec1133a3742205c7c514550a3e235828f1a8228a4205890d1186545a235c28f1a82061412989ad1a8a02fc0df87c51785102e59d89a51ac658fc6bb428f81ba094c4d685df08d635243178041051e35145148a3d0a6214946bd8d6b0266291c46088bf113a25dc205815a948f11ac06e95171a9128f612989ad051e351451480dd1a92177c2e581ef147a2304a8b4a3d8bc22274af781569453094c4d685230a3235ec0708d6a88d703740c2846b14550a3e129828f135911ae58f846b096710bc6fc446b8f8a10a458f8253135a17842178a3d0aba37440ce85251d82393c163815c8853094c67989ac8817102cb7244158bc2177c21441859aae105451540dd830a298c06e8a711aae211c2f088510aca1f1c20acb1f085e3a0a06eca690a1e06145318253135a211c42880dd0a4a14cc52384b30f8e2c7c20a82d11cd229cc3cd82d10c5613c472c4415830a2144531884709661f1c58f8a690f3611ac12989ad0a66291c2928a710a1e17842f18b451686295420a8dd11d8218ac885446b94d2094c4d6853301ba068c53b846a81bb0614531884710a203743e384b394e212ca06eca710bc215940c28d7b04a626b453485251ad61c943158b1f1abe14cc523850f0f361d4c520898b1452242c38884111aee119c4d28d6301ba350253bcb1f14e710bc6e84a7194d2298c12989ad0a664e72534c253135a17842ef8a7114d2157a538ca6304ae178412681c90abd29a60b485ca830b0614528800c830b298c331818514cf093412b81c90d59299612f963494c70d1c126884707fd29866378a2c94bf1f149da48878c42221a52dc02105dd209e29b882694b314c42e44a559af610bc7684a53801e0aaa528c253135a14c44134a4f80c24ed42ad8092949700cc165882294934b4c48188df02621c9caa2862b25a628b448483912ad1291e01f80351a8929161b48322948310ac2178d66947f071c51ec5e114731f142b24a358d1a1a3c6fe8b6b1be128ce310803f082128b6969803f087d28ae21b800c904f1ee49db456b8bc2177c09581330a0e) (ReplayFast.packedGroup 6 0x10944f047918f220e125e1c79127952ede31886c4801b003425385388d670954359830c976721b41a3934508020f742b6801104964f14a324bb1867a21ea5d7c4e12a1d28b62918a2c975b153c0e540b181620bba4dcc2c705764422106c26d041a032422c89b889f713ec2e746a58d4a2f824fbc6312eca1a0c4fb86c497233eec21791ee971f18ac3178627228d2e2e05584aa836306c45b54b89834605725c3d0d9085e3d721eac7df07a929964db8a648f1f219c3c781ca9703118482d4b7b828614324f6c0c713d92de635687e696db391cb23842b22752dae25980d2952300645484acd90de0f74b3083490ace159429c84f7001a2b323c7c657084e1e3c4e44b69a5b650da5b2c4b127092d8e3638564936b21044da477f90da1dfa5b0c753084d2d1ea4b8b46956701a41534485851e1212407c80f15652d1608d811303912d0e3c881ca967f21241e1838496770c2418580650c8d298e00c8a6296673cdc21b905296631d4c2114389870e0ccc1c44b1f8f1a0e6c2ca4b1d90ca117a570c2f30976072c18687910cba0ab256fc5b11701191e14782ac89131224323895695af098c1308af88f57147c3d54ad38f56148c9374a63801e298a568d29f0f261862567d5f90a72151c2b24acd8a8e1f9c0e54acba0ae10bc7a24ac9886e49da563d0f9086e3d7255fc04b20452af628c852320d52ade0a19384956b405428b900c956720640e54ab1abf2072a557c46921c12ab6809846720152aa6a878b68954f2a9c7ad842f21ad2a9e21b842d1ea12a9686a842f1eb12a8e31c96188f231e543c8861895431a740e54a9b8bfa370254bc75d0d2a0eba54ad66d06112a4e34c8618952300840cd4a8fa4863332546c80d102e072a3d9c7b30f86072a545c5fd267d2a269da839b27892a1e31c92230d892a16135822295072af40ad43f587ea10dc2168fe289372a0c24d8f8a950710b42178f908fab1b143ea8618950310dc8384a3f836206ec0e4401f803e28fa53fc3f907f6092ca464a7da03a412a53dc1d113611d9e3b388490b2929e62d7946094ef18e46694a738cba3022538c42506fe1ab430c4a698b9e174c280968c94cf04d42e547678ece21944124a6583c607224dcc2ad13d626e40e44a63803627ba530d76505dd089e128824b044d29562a581ca94a3212442087c6949f085c10781c89493129c2128362948f5e743624a418c6e2c2250ac637142a1b1251fd225086e3f3250ac6bb10ce0df44028a14947b20442534a378bf61814b9c4a35838206cc2594a2b9d3228a60da81c30391289e34a81f493f31d744fc4a198966033a50ac28f0c3128464f581c8941b1fd43fd91aa93ef203422149d1ae963c5434249cf8d1a56424e5c62d2589270e314862d21f926b601c9170933b44ac8ce82b122bd263e15c82c5220d263643796608b0b161456e49258d1e249212ec25d039525268ee81312179208e36e8c40837331fc25c84cf182d06be02481af037212cc41180cd04120c52443d1b12e225b6243ad32708e611848de4855a9d23f82429c24b28b521460c681c8908f1dd44219475226920fe133808512311f4e430826901065eca395c27101d207222b8d6b92df90f461e884cd096e2be4b5c8c1687a330ac57d84b52d7230621dec32707ba0f420e9c55700f501663e982630bd2254c4a1898f03a615c44aa933111e6255c47583ef10c234dc69c83bd07761cac04f8151029e18249e992cb127601644738cc306450b9617281e728fe0c2a3b1c6312e3d0a1e1438763058e0b248004823802a12cc02489d101991f5e0e587532e290f0631795f680d301a403281c8807b148c01e862d0516057441188b910b224c41e087d6904f14b4b2147d78e4a12fa3dfc659183e54a23d8c20903911eae3d585110a3a43c23d5d6ab21ed13a643095e7257a5e9a1e2c6df10de09d4a598f1501d24f1c1e281c909d24dec2ea85fb0c0a0a3c40686c4878b50a478a94b30dbe21bc1e280b107ee349c17793e30f625d923bfc78d2ca9140e3e883d90a051d8e89291d9059e3eaa399c87b08be10944fb47318ee61d8c39887330e1a1c540e54763ae6e1dca144c629051100360068a188ea700345084739801a530a32bc00d0cad0236006808c8d6300343eb437d801a0df21d7c00d075d1ab600697a88c0700345c545e3801a289a2f0c00d184d177e0068b8887ef00341fb456b801a1efa0dbc00d036d1506006921a8a7f0034b1b415f801a057a274c00d29ad12ce0068cde8963003439c44a7801a5d52242c00d24f111ae006941488bf0034bb84459801a3922221c00d1d4510fe00692fc88530034b024425801a33e220cc00d2a29105600689ce828700340a1440f801a272a1f6c00d29250c5600693f6851f00349c7425b801a4d2212cc00d1385095e00687aa84a7003496841f5801a43320e5c00d10a90726006825a82430e2c5d68eb52dd5038625394bc81bb00345088424817f1a6417582ed286100360fa800d01ba02fc2f18a151d5e10ac6e8400d807e037405f85e10bbe178c215843301c258e40068a3f14a23a0c768862b0a464b4c524890d121239b444f89772c823b04099872502420562070c5e30bc202fcb1c80dd0856177c23984611d9a58f475c40dd839607d42f185e1017e58e412989ad108e214450a800d007e344421680dd0392)) (q (ReplayFast.packedGroup 6 0x46dc234903693cb4b7c97140ad90de4e7a046c0ad0119272602180cd109b004442649b988f247023c8c79105020e024d9c3c724a211a483143c788e20f1a4ced5bf0d5d11d623a903d08e640da23ac47508fa47124cacfc3058e44aa4c7c86b050a1c245e94983859248624a0c5651a4259d2456cfd5234a0b5491c48a9a49210bc7fe4145828a07223e3c02313a51cb643587c68dd711f47e44641aa56566c0498565062a3d8c8cf81ec8c135534b8145eba4325aec8ce432f865e0f3a15ac2b51e72119c7a142b588fa11a47f4420d841a3e948aa82b5223d13cea9784f28bc759bc2e7406f8d8e151403745bf8286178a279cb7d0b5216ac5dd44d590ba1cb42f543c788ea2e02027c04f1e290f1635d8867139226f494f40598b32016217fc11d022a07220cfcad1039505e64f4825a809f013c0cf8655296609d41e29441049a4dfc007806902f216fa0cfd51f078a013c1cb82fe802f21ac00b404f931a0e5c1e393c7009e2f543e2819e878f0e5ca8f93c70716013c1e384ad09aa13ca2dfc247049e2dac80e44f397aa2d045eb8beb17ca2f745ed817f10ba099c2d69649085e2ff21e3c275078d11be1ec8640878f11bc1e381270e362dfc61e8e3088df09d41cb93c700e20e2c0278bd516822f5c0bf846f095a2f6c5f282672c9230cc5f588a326ba255c5c184e78b5e179a237c19f10d61c7c62f8d16833f013c0cf951f0b7e2f720cfc04f16822f5c0bf83f317d21df4507951f2cd62f645f58b830fa2216412f81d1033d0fae1bd91151ece0aec88043cba22e139c8a84389855230d4153404f931a013a1bdc4f313060b1c1628f7a86c327a42b542df86c20f9419840e3933a263c659404f81c6219c02740e381c62114027d6af009d065639a836281c7038c02781950e2a5aba0cac0e3032a5d945db89948547031c064802a841b26e47bf82b11edd073665582a28243322c64240e38baa51dc10681cd009e1c4c5bf82df02422e141bd8b7f04ea0f1407182aa870f15942b383338a52578a16fca8714a65c22106c195039a013ca8883870ac90736a3b81cd0baa54ac0ca8115023a013c3898b7f288a50a491182ef079615920e6d4b3032a013c0e6894128a20e220e6c195009e44c430b8565066655f20cacb75009d05e613682810032039c0ca820d023d038e0738019001e13ac034811f01a607845bc404f839a1bac4d9976501c60cac33189e510de52cc37d83c5068e0fa425a81790c1212b42b3827529660f5c50783e705be218443786fb06660d241a58acd0b2214942e789bb009e255c4aa80b713264cc41f5910f04ce2e5462d932d189505e637583c504ea52cc1f484b510de1bec1a58c5f039a5d94071832b0cc62794038812508de2d24566859110aa21844dd89571326443c3d38b4b0eea54940bc956690ab34d462c460990de5d9419580790d8a265225acc9f16ae31546508e3d188511be25a860881c71bac43786fb141e08bc13a94b307d216fc0e6937f07ce0d1c1eb89e501c6215416f88a9095a2d241188c4d172a316c2378c4e915331a414948558dd60734a5983e90b7e08bc50780e307ce0f5c33189e500e2182425a8b491a6a31345ca8c5b08df312c2d6946110aa11bc320460998fa2d442748c4e87d72d745a68a7b16690b7e5ad8ba718b2329c4548c64839b1bac07c81cd065621bca5986fb04ea0f142ea9477068e0fa462f82ff069654442b3952b0232143cb09901f115a00ec882809f176a11a4a6441cd8dd6279443794b30df609d41e283d7068e0fa462f8a0f07ce0ccc17f951107d654ac69984ad0232038c5a48d35169631646268b9518b6312cb24867510c258bc69b8be10b5a07340a8930705be1d1c3044d37ac265b1269ac23116b65a246534b49989221745a44d33a8ee5eac8d842ffadce0aa45bf85d481c7327c62a8ca118f2310c630877d10b2038c14b87d105fd1bae43586ea9a5315e42e449ed832e27b268cc86b19bf1c7c1958cde9693310c61b8b49010a51ca68bc32b110d317eb8d8f2118be0f1a688c9e90f72209267ec7db10491d9e3ec81ca8b2b16543b34cf982c605c40154b7995ba077c5bc49f9ab2a4b8a4f3c1430a15078e0f189d490a3201436246db90a202cc4ea459593ce1e242ca46d98db21b6c4fc4c9b851e0aa2645cc9b191533ce3298f9c97ef219c5fb82a899bf1b744434a6580864fb4532802a83cb07942c44cd98c6e1dca66bcfc5243a0b3c8964bbf8b2633d4672859f1771164e5df859299a704845c24cbb894e1dca027d01d1efa047c027814b134e039c01547938c3219863c986608b1b16342c785252709236681b91c7213e464c46c91c0996b071c30b425d8f0e0972659d11d22a60acc8ce4cb18c6238ea4cdc03313352dc62fd860516e20352655c07b0ac931fe471974098df17ec303877289e300c42784c6d8442507a62fc06327d90bae34f82ea80af015c02a916298831a7c0e5475d90d6005c4a087190f8e1b643ae43878f2e06641c383352af930d62fd957e984f27f42e942e985d60ba42fe801101a90f2e0cc879703920f2c0e54c23a3ae10dc7d44c1f86760d1c1c24c19885e3e7a60bd76105d530262a2850c904b219c4124bffa07610b48194bfb9eca10bc88c4bf78d721aec4de8b4297df203434a86c488c311d4230903497c340b423e919697a7) (q (ReplayFast.packedGroup 6 0x19ec27d88d98d5a2eda27dc04f002a1c7495d832b138e278c6b18a990676276427d8b1911b1358e02786ed16bb0d6c6b549e3816e4d041ad8d9887d70fac02786ed0aca492c8e6966b21360f746ce8b5d1ac62db44f14b8b814a2e2a5aecb1515c60e4458149e396ae2d6c4f18b3516ba2d34a42967e87d70fac3048d9c9b4f099c17c43eb9b4e1c441f58d450cc6013c2b2924b162a2b8c5888b0304ce1df489a8db789822c1a1f5cda707d636760278d9c87d74e941f54d39816a34e26cecd9d0ac9368e6d18f870576452220fc0f3083d36ce3fd8afe988331046e04d9da49636746d7cbe5099e2bb26d3cdaf095a21bc200826f009e159c2b2850f24960344027958d1b4e1bac7994da790de100412592b92136013cac68d9d1f923ccc1f5803b1b4e0ba47c34daf90de013c38e92bb06562c648ce4da38076368a6d3c6ed1b471a3cad54da1898a130457c4d6396da358a6ced58d2e0936665f28aed17ba2e0ca848bea95cf09845734d5f9abe2f6a16fc2df06c9365625885049b23129c8934d8b858a0b447b64d87ae5e07a26c1c81b0d85013602697089aff19cc651436d86da2f9a6bdcc7517b60e3c62642e987ba0ba26bbc69f0fcd35be02784d89ad728845f28aed17062fac5ec8d67a90a0b926b2d77b213647341ee8c3c9ac72d5c2678ae29abf31d46abc393169d16162c281c89aa312a46a4c0f328810dee88e8fa1059646721adc35b07d60dec9af4d459a0a41148ce4d3b96da2d6c1c78b4a9a6b110c30c4d2b8dd234aa696c04f01a134ae07a830e989f522430c4bc987ba426a3ccc65527c11d5e0e586570f311b5636a937e8ea3094418745f18eae17c43a84b7b809a03524f7c32125b526ce0349440935f03a431e49a990de34ea1fec27510da0ff2352c5331a55128e4ef84a28ae307240a18d34880b173c5bd8538878f07f48084219935e26a20a2c3c7028a26ca108c4051781051623d9058822f086410881c8812702540498119022e4fb418a814510da1a941ff41459a5a0254027868501264fb4031811900862f24acd952b00e20cac2b889ef028a1594627902124962db4a794c4f9a5a313c049951b27d9313e1c58093012a046402793ed00c6566ca958043065627bc2b8807126ba31a41cb8c4e9a5b024c9f68063012a013c08c8bf898771a5c6fa4bf98d0a46c25c6c02304365e8a5bec301213d06460a0819096db45fc1c68c58828b525c5ac414182820512569c04f0d852abe027964e8f571eac5694aad955a11f455745bf8a2242822c2c5850b7d2d264c1845c968f2d1c23c847b20792d1e8e9847d207100a661d802895431a6c34e825b1a59290e28c8aaa8ecf21a43b349838d362a82283c5770a0d250640e93a090ab0b4c162913e8ebf10ac86b464188be191a25ac259151a008a257c98322550736436878d16f9024e04a84af2e96024c02384af012a5dec37d8ac104ea210c1ee8640812712bc04a974b17021a142578093012a2db411791cd039a409c5a38be917aa2f945f38beb04ce1b44b2641cdaa562e045b68095012604942578c4b045e01849598941039912be1d280952a3e2e041c58093024a02545b68071171a0e5c1958c4f095a5ae4257411da3be38d428f9274812702543af811d090212d45b68855169230ec014804701260254a9580d50bfa11748cf856514863d8a5a4d13110ab12d43af8b6d10aa30ec0148095023a12b45608b810d0a54ac04a80712ef61bec11783dd1086190400789412e0a4acc30b49418aca3b744a094be90ab2e0462584b5874a2fe45b6838b0ebe12b404a8b8100e20e5c117951f0d0a5c1425a8b4910aa19d481d847d23ad1d96248955b0ec91d7e04a875f2a562db423084752c263bd413a8e189a83092c2554d399ed62eea69bc4a12c1d30ee2338469207930be2508e8707be173a5c2cc2f2a1d2db661d977b17f22e0403880952e96274437d8ac1045e09d442183dd0c82011c5c28b6d2566409c5a38be917ce5c148bf928c96db04942b2959b2a560254b3a819903da0bfc8108b6d058a2f6a5c2cc3b012a1bec42182752ef65d2c56083dd0c82011c02289d117022e1268acd1523b242941e991949a6b15ec2854d33a81e4dd44164d218f1a0ca23cac7952889345e17982ec9a2b0b048a6907f07a645621e8c4ad07a132ce0319786995740ec85291d9232a07e43fb89c4987730ec1cd838b170201c45a78c73189a51b46384bbbac1e1284aaf4b85970a2d3c5cc8bbb02a64292627cc4f2e0930ee5c08b8d072e313463a8b4f187631cc68a8bda98fb2c1c5ed831718e51eb63d687b70d5a4e8215bd15523a20adc88f4c5f8c621a043029694989f12d45a48d350626315a61ecc3d17052fe604a951f17f1312e8e686c2987b2f945f5846f17b130d64ef84a897fb27341864bf997021b0a5f0c061256603a49664bd38c1a460a5ddd54f22412e166398bdb0ce231d25c0c04f01292df61cf947a96f30caca3b4ad18066569a278c51b09e11b8e42c86e282bf09ac0af47d3899e1f4a518c5af14610f4e29183d28adb0e5c2b649c58a4656723efc7a913890cbe3ef832e85cb098c99a40ed81da0b92566c86127591ea63d48014950f1aec35c804f002a1862371c3910dc529ee42f8bf894a7146c885412d87e204b2194d6c106511d860118760941f149ca90446188c2) (ReplayFast.packedGroup 6 0x2b020f3c381070a19749f740e5934e022c044807103ce3674138804f01f2155c2ad81b514522cc4342872b05fe386437d8843108a039415384fd2262185c1e882b7091d0396072832889fb1a145fc9551056e38220f3c24f04e205bc2ab901d03ce0d54128827f13ba022c06a82510bfe547c202448f97aa2f74756892c856f13f483a41e7809e3c74361824f1b3a05bc128804f203a156c34283dd1e3a143c0ce861113ba0f1c2e7848f067e276c0f382b71af630f45f586ab17cd13f64178d7e891f05bc2ab848f09fa14e26cec1c7134d2f86936918b24d647dc4e0923294472e4c5c18ba3174e08c45ca430fa86e0c3c6959102934f09c44a4c04f1292048a308c61114452526732811e856f0adc15ed2b327262f84395860501610ade15b82bd22820ac48ba42bd85920af488444fd850a590413884fd134e27520f3d12d1292487c85e9361208d078e0f381e29b170f8499c4ae797d616c45f248ad84be2b9a081c103115934862e1822a97c72f8c5f2859717d528865a08b8317ca2fa45768a2117d62f64a4283b09977400c23c8ffc99673eec23c8fb6991711e423390dc980332746518b591802315a50cc0d1042e28625e5cbcb169d2f165818b15178a2b8a2d9cc8b0b6632825e7c0d10092368a5e5cc75189a33346384bc5999a2c42534cb9306222e0a526cc49172630e42378c428eaf1a543ab86ac932b18dc65d4901949a2f6a42acb7f0d8a1a5c45d948f048e29a20d0c53b03410dee1bd884f9b162652257c84f10aa12ba427d1c3223a0b348ce45b9909e0c2a2d0c8c312010f1e2dc8cd117722f3c2d08bca82070f1c5e241019c36040c0804bfd9b3a3fe41668f6e8f5b1eb4abc425d8cf60972518d49d1c8d16e651885b88d4b04ec352439b87363482568c7a917f91b963168ad08cc31b9433048c787c2231a5fbc1c71965005e305801695270a0c5494ad5802a013c56a4a6f802a013c537406f801e01ba56bc28117ed28561408a148e6721b4399425d90d6097236dc2710db50036437800c94e30a1453847318c661cc250eca1d17e9165601185948d9b1b2c366896085f32e0c17c8be8878f3c9c16a8e27078e413217ccbd717ca2d0456b886105f10c361868a9504a24e22081c10502063cfa698c0bd161533ee70684a11a6515062a081ca983b450c1764bad908636fa3efc52d175916e62dc8d308b3f1e044168dee82033e94080903887ab167c67d43078fbe0c1c12883d48ebf4b4c60e84330ebd16162a485470b093926555911c9c8f0054ad6802c9c87071c0494e3fa36a10bc7d54b319c322cc271ec1970ac938ee0ee95569c03553c83c4deba45210bc7ed44239bd610cc21a900083bb503c70040f183ba03c407a84229c73439c21b8f549c6f5cac8e84e019c025d9c2fd95a09c6b14aca904d319a02168c6984e2f85760ac47b64e2b822654da29fc805102214fa143c287228a58347ba4e2783f607fc8654dd7857a0b547c148ad915a3c9c0c382d51bad387670095289c37470483180ff1fd92eb62588bac9c1b503cb07882c8b37147c8e445939bba372a108c5930b360842700d40f2ece1f7cb9983069bff37fca1191c09bff11ec23890369bfb58ac88e91c3059e3e8233fc67f061537e688f91d1059e3e926f8c63113e937bea9482a72dce019425549698da225a2505c0ef141512a603284a89bd749b421b8ff29bcf12a40778e02866754a41998f7095df15142b24ae995de2ba26f1d3d72c79198620e866093b337d44ec4a85837e2a126efd1f508d2410a6eec215041607226ecc6510bbd2eb69588579175a2efa6cac5451b29375e87981f920d92efe258938a8423164c1088bbe9bab58ccb2883cf079a1cf4a3e4dd18ce24c722cdcbbf0b3616d45e5475183c21622197c023065e0f344e6875094f719c453d4dcb801e5de2577caff07b22bba6e4c0bd021136fe424884f033d0656b2881950a150a86234847d24bd057e150818d02be4e326ddc69d2651368e1098a189b3b0b2c16b91409b3349c4291851721dd1b6636c92c294b749347f245418d3e0f2452d854096e7004c0108b7301a92af6280858e956b2af455a43eb809e219c1f54761962202f45d147538d1e1a348c040dd8ea6072406e80ef00551c7643387610e3933ce679868287a702b41e94c4f8982131458843ed87da313a144c5ef25f20a226c8cb07099e31c23abc54b0ead35de1fa847d1665359621084230c0a577a69dcd3b22d1358e195871c8c07151c3014c19ad9a119c60c91ac96bb10ac7a849e3aa9e3d9a4c1c5311b211d7602783ebacc61c621e9c3d30eba0fac43596110d46278c6b282d105720b4c7c0475d87d60f4c02780150eba1a8c84d898313c62d7419d83531a2a35925aeccd31ac9278e3048d6493b312540e4498387ba0fa4ba9804f0dda0d547b08d6a91b30f246bb44bd97462bac25e8b9a8dd746ac8d487f52349107e4c1931a832f065c20f44fb8e1219ec33c886b009e00543d7825911b10f4e1f5886b009e1bb484d84012ea647341ee824b0f5e1ee495c84fb0e1a1c440e582eb13b2358c54c833b0dd656346b589e305723d1c7bc83d31f05278e7d58f9707a63d22375c3eb1ac62a643dc804f0dda56346b58f991e663f247e58f4d0dd6148c6d149d9809e1bb49a08b5c89f70fac43587b90f5e426c1ee91cd2ea6)))) (q (q (ReplayFast.packedGroup 6 0x2e940278aea8f43218442e8ca68f2b1a5c88847938126048a093c0890126049a17dc2fb10c630c217dcc2b10be30b20d3c26705f6069a171c68f05c51e3eb618a2700491d5e3298c348dfb022404946db88f2458233fc38b2e9519860278aec8c7b013cb404603886224ba048c093011202422e6c65326d113de3e087150d09135e28883c08317147c0c544a9ac36203440b9619090b1a6414186dd033e1214a85863d00321e3c255448581e220b21f6cd6f09ad0c363dc8730833715340cd425d8d325c240088d27154618e419a804f001a291c36f802304ba4ed41868bb6855f555c25482ae801b00341d4c71118bd0cc6009801b01210036a1f800c81ef017407b42a987520596a788e94801b00340b283a32dad059600684e10e160df438987bd0c6e0d2c00a84d916fe1b141cb88bb15b61d5c6a0400d801a0344b3584e0820720b42558251049609546f68484801b1384389800d020605941cb84d907da0f746994165872e1e02081c00d09c213643858713020618e419a9709001e29cc35681cb0d8a385467d83970711040e0b2800d052a12b47b882a904560e8c1d281028553136400681651ee2167c24a836326861384389870b002a0a542568c3b036e0cc42fd945f055203b4a6f87b32cd62fd45e582f909ee2f14ac680bd2ce64ea22dcd1951f2e0b3c889400d89c200341a395110dda0e8c1d2966b07d20f74510400d82ca13842dc86390e161c4c00a83a3074a159c2b285cd159e003429c86ad0a8a1e4a2e6c70b002a136442a8661078916e627084ad2a220e8c1cb83a52cd60be22a0c6610a010cc61b18a490a824b3400d833087db0aa437e8c9a86630d8c524833107da4de45bf410385f2040c27b4541952619742a044f7966a2e8c5ca8ccd174d0cce59a8ba3172a2e9c040944882cb0594270417580da38543c741658e161c4c25684f7074a06fc1a683370692159c2b2817302ca05d4294867f0b720cccabe45b9869a0d2417c88bb2a22092471d8ded193513de1d28397037e159c0b9870b069a0cdc1a488bb049612b427b87812a220be227bc4d9095633ec5dd44198f02167c30185528407098405e8202865b01a4539414189ee1b6c53e839709ee031c08980c90db6008c1368089009e50b41178841108a0504a8983df08320cb417686c7033638aa0a0c4f7011250b442b86db045e031c08980c9004609b425681410712173406480230b7208ca0a0c36302820cc430382a92a221cae5eb8be91682369c5f246db87ce13de27b935b072e1b6c13a84f707fe21144a480890096034c5b580ab1522013c2a68e2a8db708bc1cb84f706c612b413a83210112039c153951114462f945f58be917ae08045a044f7868e12b413a8397045e039c153951107ba2f6c13a83d7129202dc27b40e781ce280a27bcbe517b229e45c143c79f5610dc8ec42299fb610dc91e41e389ee0f1a0b8c8610db5058e136822902c605c40f146db90c6328a32bc83b2269185e2668ba48c23184426084c31939184663884cd18e5066e035819a8bd7212c450942e8b7316e44f545cf809e1b9a2e6c08916c6293a2dcc089009e38f426b43818a922ada17fc7f9141a476a15ed1d30fee4752138c42511b2072a118cf3108fa3eea108c0890acd079e61385ca81130e8cbbd808883c7087c3e38ddc836338bc648418d87021e549e5416f8cae109a08ac5eb22e6470c160915281d3148c4e040e58d1e1012045d003085e493a044cd3d009e06c43428115037a06d40e380e50aba02240b782b72df61bec4229645011603a430b8b3d0ba60472074c23117d22e0c5f28bd717d6098c3be87a08117063464284cd190d022604582710502022407489d30b164acca0e81e681130a0404489dd03c60ab43c086070cba0af42a941e38502039413892db0b72050436d8a00822b34f40d8804f056e08447ee81b5038e03942ae81e30362022c10880d50bfe2cf413f8115095a06f40da81c701ca05bcb7d822f13ba0af42e687ab03190af6072827113ba279a108c1b1038e274469e81b1009e0adc072855d036a071c0f186172f5d078e17f811501ca0a040f189dd057a172c10885b9024a47422dcc9f125b506c669e83a3134e16e402580e504e206c4b5a45b98746013c3428cd301ca5eba2d9c04f0d09163602481b0831b2f7c0c68c84846308c42d585a9175113f6409880715b913ceae0836489cb57ac96443a1850201b40154231994216dc5d14121824213cc2d98c7083232ff466b418d987e31441188c8882df492c1d0855c82c332743378c9e82232eb42a940e59cba09c402780e502c20634259816f0112022c08881190ab61a140c8827f005629940a08b73038e0e142dc81e6832303940b78111011602240b0818d04e212cc0e3819105025694015419186ce09c40ce81910c2e13944ea416f82de5b840b0448f885e4342202c6250d6a4b7c969416182c20e8c56043d1ae2a2fd20c5c479155505860b78160831310d42198fb882c309c4072816101160f420b0c3a30ab64eec0c581892746214c138855701ca013c1f4848f04fe012c1aa816101561a1406a85fb0bfe43a4202858d109638ac718448f84e20e8c11783e901ca0f742ad93a310a60f5c05b804f0d0a2acc7b08127095a2f945118bd915ce51821e8c1b516d5021e01a84111106021a072c0e51b3a) (ReplayFast.packedGroup 6 0x26a4068404d809a4e94821404d815a0ca4026906906bd02b60278639065247848cc80ad213623fc19688af1f790cb607f94ec84bb0974a8543299c863ef421b842f240e0bf48f843098aee583a17ec6352ead0be621b8fbc8367085c52781b30e710b0e51a8e98853342dc519874d085a54e48f840b3816628aa143c19f02dd01f621183c714b60a1c13f82992a525d9c32f878129aa50dc0cc81dd00fa1a6431c861909520974b2c407d94b60a64a1b87810f2e01b4211807d0152012c1cd832907420d340a095b080fb296c14c97670906108ca6a82c305f249dc800926120e6020c03e960685f30b54336867320063fac50b8f448533375c14c4247872e0fe466984011086307a080c3a517910236195886926ba0424a8f8aed020202341f08e870fb60ffc99c842506ea0a3c5f2824719362a1c9bc825d17ce134c1d282f88203547c9ae886906560404b3683e11d0e1f6cbc89339084a072c5f295c705da2a1c1bb86bb090a1e245b88af305f104060068aed26ba0424195830917b602f40688bd517ca13248159024811b0cac196808d02020c2c56b8655146e20bc5f241018d761ae4434832b28f20bbc00c8be515c220bc17e89b4811b0cac576832d2b8e20d45f2830b0d3237041778019011a29cc2ef87672cae0402196c86904a2092c1ff832d151920d65f38bd915da4d74434810903a22f94431800d07f60f5c4d08bda905f12b43518bd9101a2fac027800d239920363e883d9288520060278ffe8f8f18cc3dc85310e02449a3e0c09f255e526ca454777ad7e5292382c6d12d911c064098807094e34d2365c791055a0f4a364c6512ced185eb9188248b4f2c6c2678ce48b2b013c9da8575812a0f4a2b6c1bd012513e664590f489c7119c85644d98bb6176467644c78086046423544b9905a34ac3748a55286d11b61c081c8888f5ba4208413982722d12218c02313da4a2a205c0392a864b821f2d491293630121dfc86f27c50cce6988c6a830f061c084432f90ce18cc40286b90e1228f469a430781121382149d11316be45320d8c1b105250736183863916f6073419793c50caa5b7c34087ff0e1e29c41af432f839a0c1c31c80d500220cbc8988e30865f07740788c1b0f010c1e0e68639001a0974898940f2ece2a2471841cd8c7207344008a94839b18e4b848047039a0d1c19d83e507a629dc18341cd94fe18e419a825d065d04265d181cd174a04244c68b34846f219c22f8809081507360848b351e3a042459a808917521f1c5cc410982122e945d181cd170625141178b92839b2e8c0848ba5099a13645c14109974604245d4885d033a013c575882f046e2e9c1998b8300fe5284a398953172a23cc1cf81cc877708f4a814333974604245d4885d105e08dc5d3838b2942254c479819d17060e345ca81cd877a2e5c218886b08be2e0c5038093123615b40e6887b07ae334c32a83210cf614049868ba0846f20bc0278aeb174604245d48237173e06045c1807f0726592211bc82f009e2bac5c18ba302122ea442e82670bda254c4a1807f0726596cb248b95046e1e6c0848ba9174606743e984132bc6138c8cf8ba119a2501a084cba304ce067421887e91706131c0428109009e2bac1dd8ba7066621841c987d30cea13e489a94a528ce504c2098b9f0eea20d43bc877712ae254c4ac823d046e578c3b3843f132623cc4a1929d021a138c5d08b970f4a0c442ba89c50c5622c41df43bb89720eec2aa8b9e8777281c0848ba3098e2e0c25c83bb04ce11b445189570bce16441d283e9087a27a42ca440b963a27a43bf43bb82122e0c2188a07071a169c5ca4109970602145d184c709721fa41338431140a2e9441f86732c46255c4ac88a3127e4a744be92f7172a0eec5d3839f0f1a5d2c3b3855515d6111c5d08b9f0e020424b648181082e189c23e86cb08164baa1ddcba304ce2e0c43184c72c46255c45192f7172a19cc042895311e6264c41f84130fd206743cd839309f244d453d96b32bca504c5cf88350d461d1411b89c500f6231c4158b9707ae0eea27ccb8307262e8c4308267105e13e4aac867100fe1f02261c19d012512f63938131150512e65c184b9105e2e8c5ce82670862281c25e8ba709b2169c5ca84c325ed169e434845f13d22c7a26ccaeb00fe2e8c1338ba510c65d1448c899f1e22104c5c98baf1735130e45189570bce169c5cc44bd89722bac5d188692cb62e541f4839707f512e60ce8a1b0acd12365c98b8314d20c4c3e0446d83025c02218cba308da2e9436e8b9b009e2bac2188ba7065621846788083170511b62368431174e0cac36488db1302256c2468aeb2e8a2e8a246c46d065610c45d386c911b625ec4c9866f10be022459a95e7172a233c5c180850726388c4b382951dba2e7a236c46d17361b745d284c3173111b625c84b70f8110c62188d3d166910c65d1846d174a185c2188aea88db2e8c02786dd097a06745758b9b01b609a419586c901024d1c447929d1256256424685e71732034426c846d012a3cea25ec04f0dba12f230bcb83009e2e94431832b0d92185ca50867315c910c6431832b0d92134cba2895312b224ac94e897d0e0a20345c986e9173633c42188e04901b134c133880c905f2e8c263c4c71731203606c87068f8f131c35586ed088e1fa437686c329ed131e26384c90f83)) (q (ReplayFast.packedGroup 6 0x211407c81251ebe0b3c00890fd0c4e419c217909521b6097441a42cf8b9a0b2c16790c122ce43ea158c68d0c4e0a2c55588b9117a243c4b792af0f5616742a284490906108212ec01121fa2004092c5cd0ecd00463ea90eb107e18c400890a90656173425283ff01aa1954b7d82b081ab26f40fa4011802242a42e6808d0d850046008907d21520b1c3c84011a74a04947af90a9202a03fc2e68853071618e406a86c3068e004419a90b904ba01349dc9095075a4d6c58248538b9a312a422c5cd09c120067af89ff215117360928f5f0b9a10dc87d45cd824a3d7c85485cd202a03fc017880121fa1bb4422909510a641f44ff8435085e438c875953f21b5214e85485cd202a04947af80ff009e2bb431a90a9024a3d7c15d82d12106297c860484588fa189c4fc45cd8b9a20fe87d8125086e3d7a41dc49107d917362e6934120f917360928f5f21520b1c40089c300660a2c45e896f21fa013c3768435112a43ac8718437085e43ec86d8a2f0b9920068548801024a3d7c15d82d505a2420c87d90c1015b19540564801824a3d7c027883b202a42a4576810521d61c4c400483b824a3d7c0279165215120d6a9f90e2905f02ac00a8043146219b44db8a4e8fab10d43c8c1251ebd1e3e023832b01260ddc5318090885701840484125a1521e3c87581250856436a3c7c7170ecf1bf418380948e2f1bf451d80948dd7010c95b469f892255b2349c6dd085119f6a1395fd0956212452e45418a82067a339c6311ee619f46ec957a8cdb57a4aa9805d00be293a30ec7870ac90abe14782ae830f08ac0c345df843e174a2c9d2db14e2492a187c7350701019ea1b8d2b00ce0c3a17fc59301a10af637582ff0579164e0b981692ea6159a2c6d1e70fea478a29fc08901a105de299817689bb04c4264c1fd0953147c242c03f02b6234c208432f8c6e0cbc29f4415837a159a205d6ed0533087414c43ff8c6255ec3c743f794fa40747be8162873718ac3aa42598d3e43a412c850104e21e421bbc089131a571a1bac72511110c6626783188637008c688431990c2020ca2e42f5903614c452084eb16fe1a4c54b956a85d3379cb1e42e18d2a1f52159c70f0c62013c00a8253088627cc34142b1a9fe571a13bc63513e9043e1658b8881971a149da83d2817f18b401982cb051501368cc80bf009a47e421a81251f7902fe02691f9085647c205ac2b3258901368cc80cb22b6013489480b5117224f205ac10f23ea02fc0269129016a482431480cb22b60ac495488c5126209dc8f8953f092245f4020868f1d660b84821800700164cf438b85691aca17d429d84f50a8a47f2087c0b52412119c1f6804d2252032c8ad82b1017e53745f640bf809a44a405a92090c52032c8ad82b1017e410c23e9717118222f4445896f021e47d44e789ac821f032c8ad82f51a2e45f205fc0cb22b60bd48be80a9017e52dc7de40bf817e10bc8f840bf809a44a4065915b05ea45f405a9209056254fc8fa846717b502d6065915b016a02fc17982f52a1a45f205fc0cb22b602fc388804d225224f445c88c5056209dc3b191f0817f013489480cb22b624f445c88c5016a0ac490384371f7a0464021902322fa049417a827723e102d605f8ddf016a03e41f684e109221c448f8842d240d02d605f804d2252410c065915b056224f46ef847b117a480c46e80b51a720c648be40b5809a44a4065915b127a22f446e88b9118a1a5c1588821016a45f417a8277063647c437695e10d7902d635b80b529ba542a05fc04d2252410c01c80cb22b60ac405f862f127a419c460917d1116030417480991ed6542a05fc04d2252032c8ad80ff1f7a24f4460890b05622aac28780f9017e47f43a6810f037a55cc901805d00be164a05fc04d2252032c8ad893d1182222c31782b106ea1374a45840b22fa02648fa86991c063dac75880be86eb013489480cb22b603fc7de893d1182222c1588aab0a1e07bc05c824d216e147c061920323d220842e9424d808a06f492340cba332032c903824d1f7a10b409291f0849b032c21b9206819746640659043049a3ef407f804d22520b1c56c88c111160ba421a91f9085e47c403685cc85d3410c026912923ea377c4d6424d8196410c32a9199009a44a412680610dfa503409282e923e218bc1ba92e11182242c215809106621a149df91f9008a1b7c38a9209287e269496d850f16ca1d321bad1990dfa013489482c5287e4782065c375019610bc8f8806d06ee29cca94858b0cb20c2c74783f686ef10bc8f8806d0caa109cbb380cb009a4b6caab8e3b01ea02a4af990b7120a09d420a40cb809a032c1b143759f7a0d7603082f980860242065c0cb049a3ef417c9167037e0ca6027958c85f301341ae40cb81960124342804f0dbe5e3a065c04d01950ba6a0693cd01250a660dd858c815b1f149df404d85d20a647de804d241202b4821847d065247848cc80ff05a22bc2174c08905323ef40269209015a410c23e832923c20ba49038a99216e068c5a742e985f20a6614c8fdd240d0a66026920905320ca41ba91e085333f742b6804d2412481c30e832906be1bb402380ad208611f41df80d505d217ec8be89e5053102b6056804f06ed02b6056837786524784026920900964d149038375a3320cb61698ed8815b0ca4056835f07ce0342056c32906a6) (q (ReplayFast.packedGroup 6 0x1a3c13d896d213a4fea07bc25b019e012c1a7834d00220e043fb8625066a13e41808561180a0c3c4b692a9121e10dc7a590ad1332557437e82c305e6120ca8080f7041e06ca161c6fd0585158684383cf211513e60258335267e300c63b85fd2c5237021e7c72704fa1fdc312868d255e4bac4b889770cd21d3a187c7f70c4a1a3c602896d04f74aa446f827a860342d486f9093075a249213dc7272b89096e1a3834f019e0d341c086a3105600443fb84f918ed05ee1898317195208bc59240cf869e0d3400883810fee1a8c1a38335061e12fc067827b02f620ac12d9707267e18d438d8301194905ee0bd8a8b2a7505ee19a8347097e02aca6f83cf04f6033c187834f069a00441c087f70ac21a3c4e083ad239e1a8c0bd90e508e61be46648825198d05ee008862502f6343437c950711c11586008908d211e11cc28b8c6a84f70d3c1a68011019e1c9c13e8335068e12fc187843b07021fdc312838b04f616442b089c10eaa261446f8931024a423c68683232b9a4f4c2b49317267a4c6c4a384910d1223ac84489610c9a24a22b0c34d069e0d1c1c0830f066a12fc067827b0022145c2b08125211d15861a7834d0022145c055834707020c3c19a84bf019e09eca6f922b0e4e09f4025827f0d1e1584a9d85770c1a5264ab2850b0d8e39ec0a381c88ac30d3c1a6801107021fdc31290a110761ecc86985611b32190c37a92ec8ac318d436496248a7f18d4b12427b80221fdc351882b04b61eac6ea851d21220eb42048cc884b71fdc4e0856119d5033e187834f069a00441c087f70d460d1c19a80cf0ae2096c41590b308f233aa12dc34d069e0cd41878347019e15c484b922b097e421c347827b0156537c12d81252161096e19a834d069e00441c087f70c4a09fc39296e50a7e261437686f512c242d431f86351542096ca2a86188ae300443a6851d024a42ca067c0ab009600442b8874d0a3a42cca9d85772f321a6c99e96b9019d15c6857847318d50c3e2878381069e0d340088347066a12fc2e3830f101e27042b890930dda1be455085cb2119203e1a683350b8e42d41a6833505fa1f0e72190ab0bc710bc7a545cba63648ac50f825b0d09171e19a8347097e143c1c0834f069a00442e3830f861e425a2e3c335068e12fc1a7834d00220e0437a85711c8610dc7a545718a1e1fdc312872713821d5429f8985130e1a24498896f263617bc2b495cd211e15dc2b0c479212114fe312899d0ea912fe3508d371b810e067218347069a3d3c21b90cb085e0bf4861437986f22aca192c60714ea0ab2187c9c12109066e110819a853318a4aa5893a83d704c43938b268003119c00041558b8e1714b28410782621c9c19240018d460004150905c800300040ce847324a611e492d813921be041c0f78155227a545c460889d0812055a0aac1ef011200540ce804b157e462414c92610a622afc8c4868f0272437c01f86270d460fb427086ed0dba07ac92c85190266055444c896f0d5e1fa4b9295fe83d718ec298873503d61c6214cc221245e07bc09c90df007e189c29187f7138210348f9925907da05243a0852514160e02083c53f0003000408380d08337207ca9340e9869e0cd493080e923e5041e23c925b000211cc929813921be041c930925b0cda3f9c298855f0532293c2a6819a8533095492d853105324964ae59215021e2864025913c853315140cdc42f2481041e23c925b08e6494c110922f03de000409c90df007e189c05b85230fee10344e2925923e614940a487410a1614241c096850a8a035c5968d23248210bc083400188e6494c23c925b0272437c01f86270232046c0898fe7033600040f780c7044203245278023245e1b1c14c92610fee10344e2925923e614943a08380853314c45a9856103461ef490a419b8a1e148c28c926124b21cd41878570800311cc92981191fce046c23c925b0272437c351842f07da490424b813b24c200040bb852524b21c940cd88410532219440c8565245e14ecacf8939097d0a660258c030bc5066e02595a516d610041cb819a82ef04ec2e985cb0ace57e4432880f13f904ee29895271026201c558400188e6494c313847924b604e408c91bb21be3f9c2179241227a0b1c01f828b1182227445f897707da125c7f380f921be04ec0bb9215034600044cd4177a4c2437c0a0879b0f861ecc1ba92590a4a15e46ca413badae549a09cc049043a0a640bb813b027256b21c0c2170702293a400d5f50ee1007600c801c8db7189c44a45cd88e61b6a2d4c5a90b991f5607797468f63098c456479384261ec2037c7b91305007600e806e8f23022451c473385061cca3b3c6531b0d0bde0e8885b07e611bc96586f905ee4c1a30ec71f001a1c622e6c267090d1676084940515d912962a580f088672eb430e42cf81121e4a158c4331eb509765bc95c683eb537432f950e824b54ec2bb860d2932142c73d8142802300443ea90ea8023004487e85cd024a11f4233901521c655847af883b085e436a092c1f520fa04947af843721f618d42e6842f2e3e436a0fac1251ebe173412e9015086e43ec21790db0ca60ac48718491245636ecaf081f48563004487e81251ebe211412e9015086e43ec167842f21b6194c8748ad9117a25bc555850f022600d495787e90562293c2e942b1802243f415890f684bb) (ReplayFast.packedGroup 6 0x4740988f95066a08c41d68627090a143c7ab8dd518b90ad61d6846704f621fc954848312da0b0c36d423181ee07e47a28f95075a04c415881ef009608c207bc7270c4a1fdc01f8523138a270407b839b03de3cb44c5804b12165204a0f8f8c8187041c067804d0262390c08e8347069e0d3406182b10fee27140f781891e4d0ac67fe8cbb0c4e1322061c107019e01340988e43069e0d341588627056a3d140fc847d090a3d5c1848feb08fa027c0618885111a243c4ba844d0db6120c161c4b707da3fca15ace43069e4cfc55f8189268217ec2fe89af149e43a452d42b1820e013406787270c4a1fdc15889850a461d52158c107009a390c06788df1262561c1d580e50fee1c9c291839b04b6261c4b792af1e72583c18485690ee23cf2083c04d1c8604740678347069e400c7ec81071f260ac44e289510ff2225c44d8ffb11be24c4484958725a60eac07282b52c1e0c242b487711fe9041e1a7811d1c86400c0678523009a0d1c7ec83ad039a561c7a188e5009622744a881ef020e507c7f442b183de07e40c48f428463300ca0f83cd1fd6119c62e4189809652ea092c47308ce3fcc0928fea81ef00dc0fc84bc81cb2a6c99f404d9c860cd407b834f023a0d1c7d6818901ca01340679341046103de21a80e50c6a0cd415883ed05fa1f1434293b5009e0b0ca6e80f6858710bc8c842b1885e0bf48f5418981ca0cd4721811d05fa2e42072c3351c8604740729205086e3eea072c335069e013416187f70562062472180cf069a0c047dc80310a460ddc3cd814101ca410423e81e681cb01343fb862500962afc8bd80e5000202ac06681ef05c610348fd43778a4617c4217898b23da242c41d800125a50c0619a834f009a062472180cf086e00fc2918f970dea10b49a58faf10763ec2171c525024908c629187f71e6208c40f342c3866a390c1a391e5086e3eb2158c335069e013408e834710560ac48f391e50b1a478c23c82c285630cd4067811d1c860d3c02682b105c610dc65942e3868e04741a7882b066a013417192010fee0b0a171c335069e01341a3811d10561fe4161c2c3074a341a161c67518250ac68ff92051f721fe40fe8625006214548fd844108f212a421787230a4204ac8f685691811062619a8e43031247dc21b81891f650286292850700425e62029c053014221c213dc3ad01460b8a13cd2d3121225dc486889f1206237c29181310e4e5514ac3817b261628b41cd923b10b2097c3fa910f2ba24cb20bdc52302f5097609984e4844709bc11141e784b617dc20241cd83f200dc0988727075a4d3c0ad417b8c5604c439395d6823b44c40bd8639068e1bfc0e6811d0c7205ec37f8347039a4e940f380cf069a09e4793825d1e5e07e47cd425d8c7205ec37f834704ba0e941bb93bf11760bf432882492acd09e631c817b0dfe0d1c0e6827905fa3e74b35848c84f32de4b6c417b801a0d1c0bd41e784f20d1c361935b03cd09e6027800d00e20d1c0e680f72db20bf47ce41e7801a0d1c03881cd023b571c069d6d90ec63e72067c34d019e034c08e8e43158d04761a3811d02f7013c9ad86c2823b390c00680d3068e073412e96d881ef0ddcac640d385fa390c067834d04f60bf43e28e430d0a1c445c340cf869e0d3400883470d4618941c087f7019e034c08e817b08fa00ec220825b0a1e09e42f7897112ee1d3c3cd80f70c6a1a0c8b397650ca6013ca1f8aa504f613dc6fa81e7150a159a13dc27b086a123a13dcb5d1ea903de1a7834d002205ec23e83810fee09e42f789731216034c13d875f17ee03da13dce4310762a9a13cc2b104f609e41a680d310761a8c5be42b184f60d347218aa684f71bb48b34279869a1be421a8e431e91096e312875527be26920bdc34d066a033c80480d3069e00441c087f702f64014347830f13820eb413d84790a1e2ad447e900f07b615dc6e6417b869a0cd40679009023a034c1a7801107021fdc1a3960f200e05ec55a851d0aee403a0bdc569002218943518755130a261c498896f2b9a40342bb900f105611e430a817b182506ce9ba82ed09422aa208ec0cf069e0d3400883810fee189419a85f70e4e402423e86b512e6242c4d2850f0bee0d3c1a680110c4a0e043fb8335019e1c9c804847d0d6a25cc485872521621c8c06988b5216655949aa8545003642acbc585e281a7033c1a7834d00220e043fb86250d460cd455680d30bee1c8c39387250d6a402485690b112da25cc04f803b121e242c22794810ad2143c28285450f85034e1a686a3019e2ab41a7801107021fdc31280d30eaa262c4c3890b12de1ad434689a5201503de71c84350561034e1a6834f002214741a680d301ee437c72184371ea503de72182fd1ea610bc86740d3869e0d34008862507021fdc35180cf155a1a3435a897112ee1d3c3cd8973111625bc1a3833501a6027c3e080f703660f3c08e8cab1b3200bca5381c7275106ce85990b50e9a10dca5381c71e9503de19a834d0c6a1a0c9da863f12c609e413e908081a70d3c1a680110c4a0e043fb868d0d6a25c44bb874f0f36033c19a900904fa0f3c97590110c7e52d2017c02f197d033e9a080cf00960d3c1a6801107021fdc312833501ee0004271827d0e4e06cc0548abf267e034c02785fd03de37041d596a507b62fac65288fd0d4e199a0d9c4672116))))) (q (q (q (ReplayFast.packedGroup 6 0x79a0e6c1d52a2207ac16981cc83d707ac0ea95111f020ae40e641eb83aa544416881cc83ab54440ea81cd05ae0afc8ab41d5aa223ddc7d382c1039b0004304411d955e0342083c52526a904162e6925508ca49a207fc36300020d7a07bc6dd2a1e3542074c63505fa194c13b8659286e162c9da87812a521c542a5941104b215aa072ccfd14c102e65a7808517b500e601c897f286622e405c8870819f1b743b38bf0817750fcb6c40a386660422050c3f312d1026e31e84e08133206c3d6408b809e15d203bc735227101d629883ed092e01d42ae855f286e1ee43db87bd060e0f4ca9a85fb0c0a2c2438c407587da126424b883b0a6215142a6854b083a01d453380772b121ee408b963b075e008c27088070b922af431b972480ef14c441d854507da125c2a5807514ce1264a77407589fa580202bc5310aba157c1f683070dba0eba026c6550da9007e2a2958e8003000402b801f019e026c018804d023a0d1c1a7862b0a4610d48b3804f00ea27140f581fd03ee07cc040808500ee2bd45788aff011620ac2e0831b104a2bdc57c8afd0f921114430857280eb047400080cf009a026c018801f00ae459c02786ed0a4604c41a38335069e1fa403a88e511c2227446e895102b207bc0408085063e2ba461782bc80eb007c02b87f30fda0474000863500ea033c026809b0062459c376842f0a4618ac3318727026209f41c595452b0e0f640ad84851132226c44e88dd13164c2c3cd93b50d0618fc32985f91d9645b49a08099011646cc82a86d301760c7204cc3f124c501d6067804d0136015c312801f0fee0004018852303d606743e283290d0901563e285668003026c21b801f00ae01543fb862500ea02dc0268e43023a033c1a3838b0a46271413c89c103de00040c4849b10763e3a02ac0750096015c02680cf00aa0264050958711ca2274ada8950814301d4026801f013604741d583ad01ca10dc8c6405580ae033c00f809b00620134098811d085e022c02a80a111be5514ac38367075a028c1d580e48147461c3c0914a8143148c01888972bd9022e098827d10e221e444b898511c605ea03ac11d00ea033c721804d0136007c02b834f1b562a040fc81310a4612140e683f5086e3824150953f231901d600f80570fee04741a78dab0136013472180cf068e0e2c05180750fee271421a8b3301ee594a03ec545014101d60fc89c480af0d3c08e80571c8601d417e808a80eb015c08e834f1592026a02bc0571c860d3c1e382fd1c7d015e03a87c50b6601d43e282fd0c6a198c02b801f0136390c08e8347069e0e2c9da807d057610bc8b7407d95e22bf43d2899712b601f425680e90b2226ec57c40e9905636cc454407d9b42491203ac0571c860d3c211807d01d2582403a40e9869e390c211834d01870e9409240758cc22bea02bc09b069e03fc02b8075086e41ca03ace43069e0bf4565405780964d1404d8105069e028c936834f01f22afc8c7801f019e026c018804d026209f4721807514b620ec02b80e8814710dc04d405784f6028c46a401f803e0d1c1a78e4304520d3c1a3801f1c860bf46f5401f8136033c026801f0c56015c39380310262148c23e89a504b628b4242890312121fc446f89772a8a561c985843700ee579c54f8cd480af026c721811d068e015cb69401f868e047400f8e432da60d1c08e801f2682413a02bc42f05fa489a00fc347019e0134393801f0136030c17e81ef020e1f1431a8625006204c413e81d5276a1a1431f8057009e012c0c480cd013202ac3a993e883ab14fc00f4107885e412200fc0c30c4a0134067809b1c8604741a3838b003e5b5421b80f784f220ec00040c381861a3c16e8625009a1c9c067809b026209f408e8347066a0d3c2918951090a225c44e8437086a10bc4b0898b0c7e4c2c3cd94b50002489441d8be081bf179441d8ea0818718940268727019e026c0188131068e0e2c29193f1090a10bc1f88467018617947198ea12a7e3a7a061c6250e4e00c4098827d0a4627144a893f1090a1fc43f588971136227421b86a911be17e44c595870f064c2caea87a70c92264447488f31de1026e067804d0262390c1a38335069e0e2c08380c31fb6356c6ac862b0a46037c16e809b1e6a12fc0c48fcf03de119c242409b8a4600fc393813108fa096c4d28a2d090a1fc43f589031212097c0f888df12ee5514ac3930b02fe52a43be88f711f223d4475824513460dcc04d868b0535037e72183470186041c1a78fdb019e00fc02687270882148c3158d591ab604c413e838b1f121a3c07b92d3145a12144818909120e097c95488df12c225dc4b795452b0e1d54985817f076a0ecc3f881d5040e2a7c9718eb301be1b3432541d58f0622ac45388eb12ca19241b940f7820e0d1c0618e431f121a3c1a78fdb019e00fc026872708823f54315847308fa119c7e88f351f9e012c07b8fd3283e3f6c291872704fa07bc10b820f12a2225c498896127a618fc29d841716c23f32092c04f0d0a050207bce4301860d1c083834f1fb6033c01f804d0e4e11041718fd48187041c067804d0262390c08e8347066a0d3c1a680c301ee0ac47ca803f0d1e08c415a8feb058611cc23e8ff31e8a04940ad88972552237cae282e303a9049623e8f450a1e04947ab42c39c860d3c1a68347019e013408380c301ee) (ReplayFast.packedGroup 6 0xea46d6411d81c2004408e876b0d2e0c7c401832f0fd20ccc3fe880b102a208401182870a2e0cd4370879d0aee12c436e8456850f1a5c21686cf063622fc46684370f0a20c431c970f00c60a1a197c697065e1ff436284eb0c721e1419a842d0d9e20dc18d88bf1be50cd6291851710fa35cc370431b926e118c18d432f8bb2175c45a847b0a3a0ccc48689090ff2230c4a785e50b7a07ec43e83530f0a37cc41b431f8d2e2edc34b87e906661ff440582b32d29047634b9585063e0474af0832e866717642eb88b508f61474b85432f8652397a08ec6972b0a1b0472f832f1a9e1a5cac2811c865f013c0578765065310b4726431f85b21a5c18e95850022176c2eb804f0e261aec6468ca1063e32142aa8557193e2d5c3908be4863f1d2c64f800d2ed10c7619585db0bae1b0436286ed0e2629bcbcd87d9033e3232017c09f289e1ed4017431b80fa1b82180c469289e24745da40b3885a10dc76180b31ad90b363b5847b0ff9040e0cf85410afa14042bc865f02050b2e31682c525c1079e2a281e6850720842ef8dd281eb03d46a382d71c1503d616682cb1ae1038607a80e10bae0c04ab68283281e0c6a141c837060203d498982830d3e04645fa431bad6e3272180c2830602044c08d801101ea1b0c2eb831d0636321218ec5d90bb6175c6468d2f19290c6e3ce86c301120c6c9ae8b008637148c28b81df1b86376c40a832b0b0a2ada180c7290506022400883010a3a145c29187fd0dc25bb443e430181c21e8c3488923129e24dc49388c3002203d436187e90506022423186e105721ff4b76887d007e25749d28784857317642eb84650b750a0e07a86c326ba03420efc51d0a46378207ac1df01ea013c3888e5f086e28946a741df906e03d6070804f0bba175c63c8b11281e310c1888be481c3038407a883701c22cbc3888d4f023b10dc72f40f585b220dc070c0e1023a4d7436140e1aa1a512c55780e101a21c4c0ef832b0bba17642ed85d718f2323464a80f529de1f949848e7d2bf10386a86869906562abc05482830bba176c2eb8c79191a03d407081f50dd60f144188bb700b710dc40140118dae0044791805b1af20c0438882b886031b5c0088f2305b32abc27042b9886e3c7a02dc2d90dae004479183011e3e016c77382b91c2601045978e450d22399c2d0892685b336d402d8ee708d20b62180c6fd2b05016e02d883b0dad0ae602d86d706360c0202dcecf00b6384c0008e9b06363b9c1458e670bba176c71682b9122a3074722431b80223c8c733803908d24e946da405b9d9e004479186d70bba176c18d8f1f0c621c444fa8e2d00b6193420d8917118624f4733431b885a3b3a008c0110dae399c18d8ee708ce00e218dc5dd0bae124463c430190763b9a008cecf002210b478f40119d9e0044709842f1fba35e2145c0470855004636b828b1172243c1718ee7002210bc41d8ece85c7119cbc1428b802200cc3148e67058e0a2a008cd79002236d423e82d881671d94057c0af0165014608c86ea80231b5c08c80511dce02ac16c84791e2e502417180111e16545c28c88b912625df216cc0391ccd014602186d7023217742ec85db0d1a119c224891f12225cb417c8ecf00a2018420d864d1c5909e6bb295a30046449c31996d10e01040eaf181028447020413c94630349058e1f3816304450b0e23c8614831f0784135818f12d6276424c867c8583109c24e896a857f026c38c84e0856b0dbc42c8b54851b1e7c33b828c84cb010c107846a83e7022400a849900c607ca0d5c08104ca255c4ac88a3253a06ac11e82788423084483782b484231e6c10842b5845e32ba158c81d00460cba150ca291876116a0b2c16518650a6e3e2808a84fb0c843a2814d01fd09ee2d882631fc24ccc996427984ca1c1a12dd1a908fa40c2118c25f2c3908b6b5e866f099a195a114ca970e5907ce1358a10807300e40f9822f18f907de983874702fb1de497840e78d0a07aa01ccbdb03e621bc0fb840104964ae411486550cc60a5484d804f04de03441eb898d0126039c3cd8a57160e357c5a78c710212351403f8d0510c2504ca5287772a4a560429e814f1f923ccc4ab817d119e00e416c422983e621bc0fb840104964ae414a94112136263404986df01ce1e6c3d493e30e3e334c34c84ad0c720fa45bf8bcb05c22d0a0fbc86f03e61b7c027861d0cc6263402780e7160e2d3c638807f09d20e5c62640e781ce31dc63a8d3d045207dc0f9822d0dbe19ec33c8231048a2f6c5a7958d18e231341c69688848b1b7c99287331df108c62568b19281e1ccc5c2422d98fa08a663a81f704031f14ba540e78402013c073420198ea07dc0f98c7d0f521b7c1b041f798ea07dc100822f03e508060f9832b18ee31f41df94770d4612b41008207acd60422100cc71101a040462e41f783e61ea419580e710ce1c6435c86bb18ea1e1cba440e7865631d463e886503e60224b22809326ba09d4116935b16ea039c2f5864683e75544027890083e30b944ab89930da2256c4a985b10bae217c1c882010efa05fc54795e724f64a8c05081a70c8a19ac3e688b683cf12446b241cd839a024c65a81e7039a024c0f98c99039a011c1a9833b03e107ce59e81cc83e307ac0e6809301123454b968a1c83d7073404981c7204e1e3c0e641e79c8607320eac47d0fee)) (q (ReplayFast.packedGroup 6 0xb8c39485770a4a338a022c09f0dc202a402284670e5254ec30695ad020d02a623387290aee4cf403e8600813f010410a402d81aa00bc3b580030e8600442ec804b005a027c370846301be2ef443e95470e51027e41880350c4a17642eb804501521044481890f05c6027c39440a98096119c39480ab0aee033499e80eb262101160f7821d044221f42f287f7138a1f8c0aa85252a9233ac2338728805b00bc3b5804b04fe035400880030e8618942ec804510fa037c370811703de085c1078221062a17943fb89c50fc60524015802d01521ca43d184671425045e070846728421ca206fc04b0bb2118c4988bbd130a1ca4acf80ab25f61792022c02f008a1daa06ac01100061d0c312802f0ed61ff40dd84790c36253c484841125a600d443e8831008b1bf417f402f805e00440018743008a1ff43fa8332808b00bc00880030e86011437080b70a4a03543c280df10fa04fc09487290a0e151436793f3117210bc439883102da0b3c0de94eb00c21fba06ac02f0022000c3a180d501bf01143708525016e17642eb8523063e15dc68f40d5805e00440018743008a1b8429286250bba21f409f83530bca1fdc95387292a92141c3f1854508fa0c3c0d987a2808b00ec022402f8022045c01d847d1b72082c0178011022e189423e83010bae05ec06f80d51ba614b467240df8076189423e84111212253c06f890d1186240c43983011db64fcc143417b8022045c017803b0c4a11f4208890d118625fc484894f01be240c439817b050f0a0c06a8ec31c0e10bc0b68d6d051638820bdc03b0c4a11f42088909129e037c18085d702f63b6a135c5d90bae15dc2928d1e842b0a64231417b8a4a3392094c5dd089a5ddc493404588fa36e2017c129005e004408b86250bba00ec23e8db90a46085406a804502f5085623e820b8072395a0c7c5db0bae33ba0b6c5dd0bb6521a022c11708fa04a401783ed0a1e05b42af85450a92063c1268045042a082cb1d8738831f045c23e80d5002218942ee92a71ac210bc75b416d87da022400a813f0bb2175c0b68a0b147e15ec67a402f837600bc08b41298376045c094802f88fa00ba094c1170fd2143c2ed85d707da17241358577092615f42298c8d0fd2174c2e483ed0bae063c214812884d7143c3f485d32c0217241f680110e96045c2ed85d704d611f46778cff0cfa156469485490d2658ec270426b8a1e1fa4b0083ed093209ac514809284d70fb424c850f0fd2174cb0085c9057257fc14387e10fba194c874963b03920054270826b13c254b215cc3ed0932100c2a2855f036e0f4c183428787da126428787e90ba65804aff82870a9a37747ab84371b310a1e2af855d036e29420ddc51d002105ee9538dd2822f00443158003022e3b2c0bd8f070a8a0a0c77183010636143c28e8de927163c4c41386070abe15ec0dd8b6085071514248974c82f7000c08b8ecb002218ac28b8301023b20ec7714117802218ac001842d1e3610bc6ba86fd1c863a5c08b8f070a2e0c042318ee3127624dc05788c3121222d478994df09c2026c2b587150886398c16594b51c1d045e001842f1aea1bf4008862b022e3c4c292811d0a4637a40de824d2ae601143528215062904762ec85d70602347c2bb8ee2822f000c00885d90bae22d423d851d1212253c2de81ef03f609346f440df88fe186a06ac5d90bae027e2bb8cf4800f14cc2588bbf2562151c2bc81ca8007045c008862b000611a4180851d000e00be01c8e5a800f0044315811700060c0428b846901be176c2eb800710fa376c54e8cef01aa15146f2842d1b9d001e2ee85d9022e000c234809f0896249c44680110c560c0428b803b000e1b8441b802f2a6220c40f7824c81c300e441b4007802218ac08b80030602145c23485d7023a2a7401c80d505b21c2c72f8e570fbe0ca2001c11701be0384008876b1afa000c28e8da9068e038406f8d7d1b5a15b421b8d3e8007175c0018da90a663212001c5dd0bb2176c2eb84650006240c4848873121e24c44a7844b0892118c2dd80070be636943f4841b02f6366a001c4650c5617742ec83c10822360400183530896365c49187f9129e0ae208ec713102a1b0a08bc0df023a03840088d9f1ba60a0c75b8729050e3b6c08b802301aa3b7c21b8d6100c62abcab94283823a1ca400880e11b3e037c6e982871db614cc141802301aa10b476f40d58c621c445b795772d620352143c5d90bae22d423d851d12062424498894f08c616f476b81ef050e3adc217824d1ac10a1e199851d116a240c49884631dae1fa40bdc4eb2271037e08e80e1002217642eb831f050e05ec19a8523085a3adc06f8edb116a11ec19740df829a045c06f81f90bb2175c64a8c851a42042208bc3ed0932175c9798821009e2dfc72890e90072045c3b043358022038408e817b050e187c18d417b850e0c7c6cf817b117e248c3488d890d32363418e897f0c7236020bdc42d1b3617642ed85d7126e1dc46d2817b0e161c4c6c680392f3611946d485790396153c646417b8bb224dc3b88da5129e238c44d89770a4610b46cd86c30f3a1fa415c8da925e6365c0bd8d8f029214942a29384850f0c7c1438523066a0ea476f432f865e24221a3c6310e2219cc1ff87af2aee5ac425a43358c560c02197c1fb2f290c7e3b587290c560c6e2918300850f) (q (ReplayFast.packedGroup 6 0x364a047c697178e000a043c0030c6e17742ed85d70132206c38587110e262ae42e48d0b02063472016c0030c6e00946be85350ed617742ed85d7087611946d48099103657fc38587110e262ae42e48d0b1a3a1a540814025804a143c001802d120624c4bbe85271b4900b6012850f007e021c6d495bd1b62000c0168d9f0d2e18dc3b5831d1b19021e0128531000500b60128003005a14c46d4402d88ca0042012c76b000600946d4802d1b5a0c343dc87e9056236c402fc5d90bae147c01f862708f25c32016c02d004a36a42ed851f00be28cc48189312efa36942a28ce080bf1dac2ee85d708ca367c2488d0a804b00943b580030a32369439a805f1b5a18cc18687b9100e204c40f855d0886008c2a386b080bf1dac0018075005b10b46cd402b8e6a206c3d6956b1a521c2c1d740258ed6000c01f802d1a7e00ac6cd805f1b62206c0128069885a36b2012c6370e225b0c012405f813e367c022c76b000617642eb83ed1a3e12542bf857d1452562424983ae804b1c443988025005f1a5412b402d885e366c015c76b003b01d4001401180723632001c003003a011401780110a3a077c17f8da8800700ac00e8045006a037c17f8045005600d4008805f00d210bc498808f08c600b40018011010e035478381e71dc6119401c8e62810f00b40018f131dfe027c0f38eda80d30114015803501be00443158071003a00540168003112e22e44818437082210bc0348087011e045c7898f0f013e03a417e80b51db5045e015803500e2007400a802d0006004406a84651e36000477180e9016b0f4c26d408f8006004476180d51d95021e00180111c0e0354707406993960214ad4815680bf000c0088de101aa37a2015c01d008a0044034802b0a3a145c0ef8d6d1dfe55cc126805d80be01743c9402b80d20074022802b1ada021c17f8de0810f000c0228f13003a00fc04f86eb1db500ae03480030022045c01f80d51aea000c008803f01aa00740158f1b06ba38a4021814d0c56390c74b80871d9605b448b88c3016a3f747074087805a007400a80450bb2175c68795b700c614e40f28d1e8057010c008803f01aa00540168003085a3b2c031808f033a06d40e381c309663a5c015978d02563c1c5168283010d045e00e806900060bfc6f481291b85021e2328ee280d3004400e8045005e000c6d88da91a7e11e428e8e110c36037c4a5803f008221cc6c097731b0a05b49cd401d808a0074034802f0dfa34fa034c02d0006045a00ec087008a01c4044802d005e000c00885db023a04e4287851d0a2e077c6d48eff0092046c0898b8d248e050c10d820905465db47548069003a1fdc6494139806a00b4008809f01aa3b6c41d842f1d85035631580d4825311e401c411d800637a4001802d005e36c40088f130a3a0124089811b011217642ed811d1e0e491c294820908da320c27f8c80823b00440018f130a3a00d43158463126e10bc484811d0821021e07c8045000600442ec814d025200c40aa81a30c56077c217825d0272398c08e82d1145a00240434139805a027c0bd813882ab04a40228031029a00b400881df02aa10bc08e809f02f711e476d883b1d85047601680031e263b2c232811c82ab00c4008814d03be18ac00185d90822240c498842f0ee204e47658f071d2e15143c884371e3504e6008862b082224244a7802d013e186c77f8edb05063b0a094c14d008a00b4001801103be00fc06f81178232353c055803881bf0044315802f000636c46d480d588f2111c30d40ab9ada11e46ba404b922205b2022c045005a04e4022802d022e04a4055883b29be012c6a1842f1b9d012e016922b01aa00442ec852304d6012c216842f1ae235a42b58771100224cc6a389110c6a05b49da8d4a809700b441d80030022176476580df0ee220044988df7130a012cacf8c6d1d3d04a60228117005a00442ec812902aa35846e9842f086e148c75b8edf02f63b5c3b88801127624c46fd88e7130a09fc07482fd2b3e385c7428ea1148a0cec737417b8bb6175c292978882ab03542ed85d708ce027c6dc8cef0a46350c6ed842f2c0504a608b802d07da000c00885d91bd23b8c6ba842f086e3b2c78d8499092e194c8748a4f01a202240bb85251e0e1dc449d8935118624844bf86911c1e06247204117805a010c08c866d036a286206fc0030022373c75f8ecb0a4609ac04f8eb681ab00d401f8d4281530464417849507d9011601780451afa00bc0018db1007e0044291809f1b3e00b42ec883b1b3609ac6d287711266200421789111b0234fc0b686fd2ee6361204fc2e3123a5202022c02f000636c404f8d8101aa36940548d9f0d1a119c1718927121e230c4b68044815314b42bb8dc501510356020802f000636c400885170429027e017809f1b4a00bc06a83531b2d0356008851708c624c44c2802f000636c431292d8813f00bc0018db10a5a0d4c0548d9f05c64b5c04f40a9805e365c29685d90bae15dc18495491b1237546c783ad199d027e01780031b62175c346846705c6243c4b68ce5005e000c6d880110a2e36940228d8106a64d4c6cb4045805e000c6d8801126a6365c1a4821f1b26093405f8d3e805b00bc008876b01aa00b428b86e10a46102c43e402d81aa004400187430c4a00bc3b585d9005a1e14020809f0dc201142088903121e) (ReplayFast.packedGroup 6 0x24a013c5d90bae001c67a8027011d001e00385d718e1001e03a80070022000c2eb80bd00ae013c20485311655015e01d84e100760fb4044800700ae00ec0018077092604ea03bc01108fa11a402b80031dc6206ca9340758bae015c5dc80570bae001c00184090a622f02003c057007600442eb8007009e026403a80771771026601d8011009e175c590807788f6023c06a80b30e223c3a03ac011017a00e404c8011017a01da003c05702120474003801100ea02d401c8e5b03f6370a05ac011000611ec04780d51d52114c4a0409983f6396a03bc039000e370a03ac007002207e40ff8de080af001c2ec85d700ae01d406a8cf503c209bc1124075800e015c11580030bb2175c31b881d0d8a2fbc34b943b0271015e00180571036296400180570c6e047401d85d70b8603846c186ed0e260df436e811715aa02640814057823a00ec00180270b86171402b803900ee01d47264077823a009c2e185c500ae00e4216803b00060c3472f405780760044001846908fa3b8c2488ecb085a0c3478d4027800617642eb8cf508122aea003c03b07da02d402b8007011e000c008846908fa3b8c40d96010ba6037c01d80e1043e008c31b802b157a107433e40078006050c06f80570bba175c66e8a9d000e009ca0d80770e6a1db44ef407784a217742eb8cdd00061cd489c84aa804f175c06f8057000e50c466280b519ca05340018745107208ec11a88331a02046c00181430e6a02d400380390bae2a742ee8cdd027e4e2c06f8057029a009c11a8241048650ec0f0815510962d9c03b8ccb04462c8203bc00300ee050a003c5d7153a177466e80b5000e174c09480f301de33e2094c00302861cd405a938b027e17742eb8cdd153a037c2bd80070ba6055402b814d1bba15440cc84ab1972277c3b4812882ab53bc0b38a0a800f050c2eb8a9d0bba337400187351036204c40f8007039e277a0a1c0b501be015c0a6803b000617742eb818f19ba33940a18155100e163c1288075284e12aa0aac14d00ae037c2eb80b519ca050c2ee8cdd031e00ec00185d300ea19f20a1d2bf0bae33140018745107208ec11a88332c3e1d44680811b82362ee206fc057000617642eb80df0a6e04e60478cf481bf17642eb8d1f012f102467a408f802211a423d8eda80af015c04780d50bba175c66e8057011e03540c780df0076000c2ec85d7092612542488097027214bcaf18cc08273063c0a680030e8a20f411a82411066175c65c95e325b616042c183af147e0e2c67f957116cd025e01d84950926015c04780d50006025c29785810b0604e2094c5d719fe000c3a28235106604a209cc14d00061d1411a88330bae0ebc51f8cff0253235c5b34097807612442498057011e03540c7814d00061d1411a88330bae04a43ea8453153a025c08885530c66210c3c58cff11ae2d9c04482be812f015c04780d50bae2a7401c80b5031e00ec001824f0492064c2078097061a2fd2094c057011e03542ec85d719e9023e0018535000600ec34b81290c6e023c39a938b0a5e0d5c2c08023033e271cb58408f800600ec34b808f025318dc40887130d79023e01d800300ae04a424980e10d2e18dc047881d100a008c0cf41298d2e18dc6f186c480af00ec00185372856047424a849300ae053451f812900061d142ec82351066175c67a8b67197215f446b83af19fd04a600185370bae1024642411d87da00ea08dc3d90409015e00192dd0a6e00ec02b811b1076578a08dc5dd0bb634242048cda80af000c96e8537007617642ed84912bc6015c26c84091a3503862ed85d72f3d015e96e84912bc615f402b40df868a000a06ac01108fa11ec78940b58a6a000a01dc01100761d0c23e80e0807700ec08e86e0807700ec06a80df0046000c40d863710fa14dc39a852f023654842bc80b51005047601d800310fa0d143f185d90bb604dc39784f51276230c1ac95170f09037e001835710f9035616680e08077004401d85d90bae03543a1847d01be1ff428f832f2b79037e06a8743023a200c21686cf01be1b84008847d0bb6175cbcb411d8006037c370852b002203543a1847d0c4e1cd401d86330f7254843f488071026207c22180230bca18640fc83e50f821e8c350872881ab047440180030c6e037c37080d50562283a08ec0df0dc200442ec85d70c42046c16687fd0a3e07ec24f8b388237000c31b881b0a56548421684370d9e20c43db80630a8a23440b740df8022000c28c977d126e24244d287430c6e037c40d80e108d21ca4a8c804f022e200c21b842d10621b3c057970f2c26537c24e83af0542562208bc81b0a621c3c38487b91329037e28c977d126a253400885d90bae0b34bbf87fc81ab1ee400140b593ae095a04cc695010f206c29883af19b101a6319871504ae00b62218682804b0d6400140118ed6000c0168db1002211e46d480751b36009404340458e5e04dc5614025800600440168db108f236a42338d9f004a35f429a8409008900b60088409000618dc0128d7d0a6a17742eb802d10ee1cd42a38069100a207440881cb0046277c6854069804a35f400188770a8a366c29a876b061a01a2043c42f1a7d00b600880030c6e00946be85350ed6176c0168d9f0d2e021c0478805103a20446f1802309262d0c0cf8a3d039632f41a28adb0cba0d446c78d8506d2)))) (q (q (ReplayFast.packedGroup 6 0x12ca4e40218042002c435804f0aaa156c04d943705361c62010c00b009e01ac010801b2b5a0144b8a886b003603bc0e5804f002a004c4f5801726ba1c64874867b0f8a513428083d3029609c470e406b814221ac02780152e2a03bc0e5806b01e619e433d93810f8a500c87483d30832096470e40f390d60284b8a800b0e310286031806d07a60e9c03680630142157a077c8490f1605ba075cc1705dd03860088b0281bf072c2808b4881bb06bc017c02f2aa503567b29123224a00d423c82c325be02a2066d11d1486427a05ac29927a502ce72180ab8f7218cc4c68594815318acb7f40a7862e134c430807f07260eeca9240a5858e0aec83b40a1832e0fb204cd4470125025e14782aa811f44fc8fb926724ca122c929407785e612ec4e640038006028203ac003255501c6001812c80bf000c93d405d8006533a02dc0031101015e00188b2808b000c4b240438086471423891d2808711cc4dc403b8b3616fc8e4402b8b9e03ac093402789320722012c5a709821314595401d803a0cac36e8709110d007635d8697009e0054546878713ee1c7a008c86115c6099c0bf83910022255c2f48591003a2c5c9ae81090eb616645858b0f0fb210f200ec5e90b221df49be82e50b2e2c2c0848b0f03c2196a008c77d072205fc43088a311d6264c619837321762bb2005c01d0022002c02780150f721b6200ec7bd00150046385800b0c6e0ebc34a88508017013c0058a2f0e221c2c02b800d14a221ac32083d2801713ec68c40058c66129c30c40038016001400180078ca61ffa002c0030016001436787b9004e3b2c0038df706aa009474f8dcf00be3b0c2988278800f0014003800b00061ee40088ec30a62066c13c4011800a002c367801101323afa008c00500161b3c0138ecb08f2000c26b8903126200440228dcf068a39aa005c005001600ec763400b801600ec401400b80b6010c015807100ee000c2ee801d00ba00ec7878e931e0603d408785111bca14d40058edf09223052005c02b1d26043c6f280030916002a02ec02b00ee017202dc02b00ee016c02ec4371c15016e01580710086016c20184ca80b7010c015805b086e3a4a02dc00300b6007e293801e80b700ac09f814915b222fc21b88f11bca39e4201805b03460e54712405b803a000c39a85270a8a007c14185050036051ca0d8c6f084d010e015805b000617742ed87bd003a0d4401d8f0f1bca147c0218f030a4e151400f8d090ac6051c24c81b68087147c03b8e0b005600d40038011126e242426b95bd08ca3c6c34f8ede807710dc015c077000a000c2ec85d7005600ec6ae88311a8e010c00e83511ada350c28f83c11212253c2de81fd0696356a01dc005000e00ec3678119287d00ee0038063038e4fb2015c005000e00ac6aa87cb00ea3a02015c077000a000c0158d5d1062351c07a801d1ada2b64460890b00860f0426b850f0a3e35a401d8d42808720c40028d5d003a35b400380ab08ca1a7c6b0403b8e6a5162015c00500561b3c03182f9000d00ae00280070006025c0158dcf0a6a55d40de805d1b9500ae0478077000a025c6fb8007023200ec0018623117223044878931113a004475f85270086147c76180a900563adc1718eca8087001c08c8043019a07bc2618156812f01d4003408f800a023c003405f8ff6017a047cec7100601d46b84077800618ec99f800680eb0464035c03b00a3046400a8051008626dca8081f307d9014603195e8809701ac00d80490412084c06e402f80ba53aa004c009103a00bc01189d680133534abd8008805f0ac440282568013275c31993c1005e1862002c009000a0144217808f012e35841718075123e012c6a540518012001c03b80a4800b0014004805101320296216842f1ae102660018527061a026404fc0892dad02660018527061a1cd43dc80072b6203442858a090acd025e004842d085e35c40138d7480a3001c0288008800b00240028007000610b42178f031ad2009c755804302323c1c70f816d1226248417192b71dad023e00380778232015ea5b803b814a029c515400980060024319842d1005002600286e1085e20c40048913124210b440180030a4e001c3dc86fd2a420ac43a182e30dd61ca2004c00302da10b402b4005800a144428c850f00120114499891100ed00262178077122624842168003012e001c004887d1bca378401380a91bd20b8c6e9400980060024005c3451cf1002600187b908290016002890310e624c4bbe8076800b000c2ee85d90bb600ecbbe804509de13b40058005001217dc2fa841b085a10bc489892108a2023c04bcd43068a354a047c0070ada21f46f28dd3004e02a46f495bd1bc100ee4998911007601de216816d000601dc04787b91d5636f429a8414811f001c6f288031c4a0464acb407782da10bc6a58075085a35c203aceab000500ee499891102da10bc001842d007635c47558d4a807710b4499891102da000c01d80578fde3aac401403b807e10b4499891102da001c01d835d1c4900ee0b6800706ba009c714809f2b7a385c054803a804f009c001403b800605b47558e20804f1ee438882b107fd004628c977c800f17642eb8007012e17642eb80071a3e17642eb8007002233d423d8027007617642eb85dd000e344c24880030a6217642eb85db1a4a3b0c2178d6d0aae) (q (ReplayFast.packedGroup 6 0x256c1728108804f217c1cb8069077a5dec58b8b05292a04240e882e50a0611bc4d889530e8e1d2437786f90056017a00cc005011209d400c83f92df608bca4b80270626311c33883931892310c1eb83e707ba042461c8a4d03a226c42d885030df218940fb88fa805705f49834027811200141179497003209d4200884307f20f5cb7d8be917ca2f545f5826707ce0f740848bd903e2074457383b10fa22f5c17b8953047a017200cc089000a08bca4b8019052a009c1898c43188e2a3c0264027845e006414a8089000a525c5f48be5151e5a4a00cc089000a08bca4b838b0dda00645f48be504ce0adc26691350efa5a4a00cc0050dda039a002c00517ce26345a0801917ae05fc0278aed17ca009c0158beb00f20e2c2b74079800a009c0158be7009e04bc0808d6a805747340028be714de0cac04681790ba9009e0028be517ce26345a0801917ae05fc0278aed17d234ec43092e8803300145f38207000a00640348bea803307bc0028be7009e1fa41de8d6a800b009c1ee800f14de009c0028ca30032315c0158c992eea4dcc652807f021100ae0078a6f004e0014651801918ae00ac652807907be04241d1807f993a098c430848916b101e65378027000a00ac652800f1946006462b838f06421a1415b81eb052a0ad2015ca6f004e001400c8c57193a003c6518e871b164d6c1908b590552004200cc3bd004d00164c6804f001e00145ad8ae316ae0ef40628b4a800b21bc027800f065600ac58a8c9f062201fc1de83dd188e2db462c909b2f2200640bf861d0caa1e6417393bf000a519c46387a080572634027802b16220ef4070402b90de013c195831100fe00ac62183bd07ba30dc84d84e90cc61872015c07f10de4a44084898d0126013c00780190056198c06880e901bd0066437804f065612b46b1871f00324efa015c07f07262634049886f001e0cac01580790e3e3f0c00093b5036100ae437804f001e0cac01583e11d0e10fc3ed909b2f2203b41bf8b3b0c3a003419c80e4805700ac650860f077a316a015c07f0726003c437804f06560f7484d861d077a0cac43783dd2f221e0414a909b10b2013c4c6929102121ec404987110d665d64a4e89ab18aa504c423814d2ace3c9a013c027021259ac01381090056028458980db0716003c65183a3072e2d6462b807f0efa05fc95a8c9c81b70e2c9ae8ca5001e328c3a2874b190e05cc1d1839707ce2d6462b80ff00fe05fc64e832102c902869ae8ca5001e328c0448b59007208bc1cb8c4518ae0a5c6618c9d11da256c11f406ba03a3df40b1402b804e5dec0844027804e07bc0688027001e00ac4c680a116b62b8c5a68b572cce0744430806b16a2036c5358957132600e44d0818307ae0b54168909b080e5a42035c06b1a650286013802b131a1ec404981ef001e0cacac680a128ee07ac25682950072037c05e8761162a2f1443085af0e060e4c33a81ad25823fe42098b0b03a62c3206fcf4105a60b2479980011e5102864c6958d0126003c0508039017a159406f838b058a2db484d92db06763ca206fc00f2eca2634049832b1e660e5c00080eb1e563ca2050c00f2eca568c331898d2b1a1ec4049886f06562c5458880110726218458181ad25822c2c58683970f2e3b7496d909b239a3ccc0e5833d01420cfc3f38a1f242e037a075c65501d61e62074c0bd0071037e9da863513c501361cb8c368057009c631802b009a2d62035c4130fa501361398b1314da32741d1840110d2359c652402b804e2c4c1308c6303a2003c91095c7033a0e4c03f8093009a53646a28c7b01b6318c1f7802b00b606a2026cc632b8e0cac256804d06160b740ce8c9d18024c1c6528069872e4732026d4fb2b8d009e0278027193900ae0bf839718ad009e0278c6304ea009c05b804d095a00aa026c04f04f6547c6524027809e02245ac800f012609d47be8123095a009c3428246804f2f9c62b860f1945007600280690caa1f6cbae401983ea2c62007cd3d0126003c00c81cd003a009c1d28cd2804f1e044368389074a59c4699401d803234f4049877f073e21ec1a18eb480330e9400e820109c219e433d809b002a003c69e809310da013403583d326fe0aac3c68019004d01ae43683fb0cf219ec007824500d6503a026c6790cf634f4049804d06b61e041229528809b03a41e9401d81be092c1008015001e34f4049886d0f8a0fec00e81851646213c31a87570d01007633d92bb08b61a5c00e87af131e586c1e9940f0099037e43687c50801003e06f800f10da0fb46b1406baec201aa06fc00f1a7a024c43683a50df60fec06f95c72b1a49fc7f8884f1f860cb45d98fee801f34f404983ed001e312c00086e72c5637c40d8400f809e0fb469e809310da0cac03c82f10e3e10043d7867916320924356884f131e4d1400786ca81bf1bec26f40dd871604ba050c6550c6229c2035d4f90ad501968e182d71f4101465c282a680971a641ce82ee804346747d0909f021e46fa005c0510096002c1f64017895620b46a4400b80421c345c5867b0016005c435804f002a15ac3d7850101be383425582510496131c4d983d280a31f14025c86b00161d72013c065054a037c2554021809e21ac01080dd009634b410982090fae212c02883d3286e5d9c2a6802680a3002c43587c50e31012e00a878901de) (ReplayFast.packedGroup 6 0x286270801281232da41c1408d87a25b62010c475004200a203ecb23297206e2034cbb112350196032954f22450196aa7901922362b144d24063843200e202ac4ad16462fc458c404982621212023d4cb12ad010e26781ab166d00f6027861080672b04018c001074a0224027838b072e08bc04980050d0a00c4a88955717e900c6044804f17ca2d045f48be704ce08b2010c6b70d42276200fc0050025006e00291a68027004c010801f0a1e01547ce86530a8a5134210801b270a17fc39e95a3104615aa00fc055003e00cc010801300863e7200fc013003e427c01087c51f3a568c89c401f8042004c7d0801f033a068c8ce80550f8a2bbc01e401f80265b6c023802100263e84018801f1136056409891930e820a14095803d0ca61514b8f86190a1a07a422980ce808f004c7d08031003e226c019911d02b204c48c98021007a151428485252db6010c8e08631268647140d8818a807b004c7ce401f806600f400f91c6807b447445f80130042272c0d884031f3900ce010801300ca470c7ce863508060bf40464021802600848e380330c7601948e187b901960004019c0130066470c6fe80628067011c01091c70a6a427c003803c804301a402491bf0e4a1d1402380130066427c01096da8067004cb6d85332382004c7d0911d017e46740198ad9088206c405691c480930124034c745002601948e180211532427a024c8bf12ee23044858745008e143c8df80131f424474019862d00aa0084208909f0a6647046ff82910a2657648d14047a37e004c7d0801f238e1c94023911d006618b4024909f0266146c03488b9118222fc498889d12ee4b1c0ad96e50ad207bc2d287e90ba24702034c049213e011c88e801f238e004c4e580211bf901260248055a386004c21b8fa08093004c7d08047223a00cc00f91c7237e145c0249193026e01548a981b10dca574c45c8369126246749e987c52add015600991bf003e471c0238049232601a40df805480d3145c88e8fa1233a02fc7ce88b9034250da024d1bf003e471c28b8047002601a432a804900fa392419b837a80fb0a1423a84610c621a5c30c873b0e7e094c9894049827a004c0248f9d00da5d9c1d094410dd25e12034d1c70a2e44740098fa103620cdc8ce8e4907a6292c61086ab01a64712023c013008e427c0328a992385011e00f8021002601948e1401f80265b6c0038f9c8027390c2b6909f003e470c009804700c610ac08a401380d212bc009909e808701f4724804308060244b6c80132a7a427a048d5b70c6202361e9971e80fb12bcadb837a808721d403e804280cb198c000919d00ca018e331808d213e5b648d880631c86004c0238090811b198c034c56d2db100f600f8f9c804346fc00f8fa1238e18ac0348021011a18c48e28f9d00020e2c00f8663082602848e3911d0e4a146401f803d2755028688e8519007e06c49a19437232614ec05a408d803e3e848df91c70c5601a46794021829a008488e8f9d0c6a502a034c79b0f8a13c48ce401f807e007c8df8027238e18ac034879b0986294a034c01f237e009c8e3851902661bf401f9765012621340ce81c304ba28b42b4845d0522118413289c8803f007c013c7b901661a1200fcfdd238e148c3158e43233a1bf401f911d003e4a4c07180930662464c1ae86550e82009c9df84752b9d007e88e91c70a46390c8ce95b7235e053456c801f155622e42fd86050c0e19544629153011a0a7c8c983670292547416f836507c61b14034401fa23a2b64460890b113a1ffc8e392d30a46007c8df8093033a1bcc095813123261d0401393bf0086041c43a401f89860572009d6d90026447456c88bf12ee007c8e388b9126218bc0a696cb2a7254d48df853b0266146406684ef179a15a40f785a316ee470200fd1c3233a4474317879f06ea5b2c8df95392db5004e8e1919d223a2b6445f89771182242c317803f0c7e004c8e3879f051a4b4c29185f10dda1fa4355957b2389004e88e96cb00c6024c048819d0026057400f91be811b0da456c88b9118a237c14f8323235e56dc8df407f84563c9c0844079a0ca594c216912f20a101ce05e810880e31c241b0406988ea508443a405f8cea31d2004c00928aa1d645e9405d9192110a02bc56b005901362d984e0808b00140c3402b800a37e2013c55b0ab24e1200cc401264a3092008cb2925c5003e84c80058022003c5f28011001e21b400286ed065600645eb8b75264a21ec48d845f2b8e2bb4125826f06420f5c1e1830b09a604245ec82dd07710066008800f1a7a2d040bf8011001e0e948e689fb2d2e0fbc008800f17d634f45a08267000a218cba98481021209d417281d115ce0f64576895308aa03ec02d4011803200445768be504d20014376922110be571c195974512a623cc013839700d20ef4bbd8beb17b230f408483ef0fa20f6411c86ef03a201743ba8044804f001400c801115da2f94ba28957132623ac4af895309a609a4376922110be571c1798bd707e21df40138d3b1682101c951944919863a540bf86f10cca01cc07e829d07320114038805711960edc63f4027800a00640088aed17ca5d144a986ed2442217c1d18f1d19325dec5f583dd17b230f4377805e8023001437680192b8e0bcc9108317162219c418b802716060e3c008840707463c744cb977b162e))) (q (ReplayFast.packedGroup 6 0xf746528c63090e4ccc0ec4059993a31cc02380530b6a010c5ac815304be07bc0028b13164601842f3895512b24cc494e9321040500f6639804700a616d40218b5902a6097c01e8c8f0302328c64e81710bd21d6c4aa838b07224cc462b83bd18c607440ec8203194a5bec5894053808e014c589804316b2097c6398005010213146e4929d12b2139c64e405380a6010c5ac8059014a328a02cc67f00a7010c5ac804704be31cc01e8c8f030229b464e85af00de3294172885d15be255c4a9895502a2053c45188f3131250f40398ca300b20fbc3e88503175652a40e883d925964bfc9858053130901ce12f82e512ae228ca1e8993127e21740eb406f990e32740238c730b5e00f4647804316b2097c0378ca30ef602a447d88a3127e180ca1e406f993a011c63985af00862d6412f800514362c4c59181ab0bcd011e08480472ea6328a023c109193a023c430804316b2099c01e8c8f18e606042d683e70d7e315c1c88073034e09f4023405990da318c1d29670808709cc1d180891626327478e8ca507f20f9c04b8108807b3274021803d1e3a2d62021cca5008601641c58043021200f45ac8089162609cc04b83f880b30424652803d16b2016464383a310ba00f45ac8089162609a459185ed12a615644798ca329ca026462b4059807a155c5ac4043807a2d640448b130ab2328c5f380c500dd00f601e8b13193a01640b88ca3000a010c052c39317cd00f601e80312ef50166ba9803d807a32940848c9d10ba0164643855519460ec44ab88a311d6264c0568397014902b601e8ca5193a042402c8c870aaa328c1d8895311e6255c4c988eb1146217404c80a598ae330c3be97a721762f9a04cc09925b50166084803d194a16c412f85a902a6255c4aa88a326620764631810902a600f4652825f077a0f7462b817f04621b8c0d2838b19460ff40408b12807b5a7c64e8ca3021205c401e85ab02a62b344ab895511464cc402c8c57072e0ef4b7d8c63162607441018c7280b30e44118403d84be14ec0028c87014a315c05488a3007a256494e8397077a036cb7d8c63192e2c4c02c8b230a86020408681f9283102a64ab830501b6325a052c76f014a255c01ec03d294902961c888a311d608c474a814d06420fa407f409986420c9c5d58c62812f29b46b38302811f4d746524073a9b623bc2f4406f8d7e315a030c07318e500be027836c804705cc01181690abd008e0b9821b00460874104802f00c2031c22c8cf8805f05a4aa0802f0f8a2f3c2a6804d800a2fd2023cc07275e17a2020c6350002032a01ac7c5009a00741a58e43000200743888041000a00d403780471f4901be0028479008e3ea201ace4300021bb43888005003a01040378035009e023c0238faa811f0014ae780970152241c4b782c31f52023c8534097800a3e94851808f837e5632037c0d5223d0106002804f06921bdc0238f651f523eac7978f4908fa573a01ac03500823d9200ec0011c86459c388801d00de2e3c00286ed008e3d947d48fab1f36545c3fb88bd12de1abc36d868f1f3e0bb47c2406f8f8a459cad180050e221c3401180012eca390c1a887c7008e00867b28fa91f4a3d2423c8dc6803b1f148b395a30e2a1c3402780232eca00843198351003a01bc52f8ad1008a089c06840218042503c1f64047809e2634ac64021a2ce1c3435980050e22013c3e284ad0cc60e2c1f694dd052a023c04b8591004231d45838c7117b6020c02389ba8043459c3888005012e013c72187c504b6008401481c506125634b478fa31f523eac79793771e91025e41582bd168e31da047c04f291e0342043c85f1ba101e6127837880c3092403040778b2a1a12033c4d1046d018612a843080bf029499b40518502057a025d131000a01447218093131a32646058089037a205c421957b17a62134056805f01325114025940e80bf024c044833109e5014602880e50d8501460278093038e0054059805f00a20bd45128079039a05145ed405f80be1bf4030405f9816024a028c0930112014402f80618e26138202fc6370126018402880e9038e039c02f8695142a5ca202fc2810c6e0a3c04b8adb152612e41f64051800a018431b8093038e039c03b81b5037a02241ae80e900be21043db808701c6155ca1b801316320014030950f00a2063419f818680bf024c04480e906ba2cf40308637038e039c03b8eab05021d1435182f516fe037c05e8a97288a0ab41708adb0b2629c429380670b0e051402a808f00be02fa073c2810c0e039c15640e9800a01849c1835d103a206c0c340e78c1a1cdc5e140e58dfa001440e881b012a28940de818681c70c943b940df8f5a013c00a863716fe1b1454b95ba80f3013c0e68daf012a06d40e181bd109a1a5c057961308ba570c2fd86370dd6038c39680e517e6167406f807881cb2764b4540e3809e1bac34b884d08ba584c04a81b5038606f407181e117e60c541608eb128de2764b45855281c72fa4002804f0b3a038681f902e815f02bc0709612815f013c05783d281c3013c36e80cd2df1037e002849117fd00f601e84cf1b6d036e3ec85c10879034e42e8b36816b042405a83d519d5033e01886fa802307ec00840cd931a138203bc0772de102fe5788c1118262f8c60782690f9e135205ecb7f152502d62db85a519c502b626f927f0025) (q (ReplayFast.packedGroup 6 0x3c292800a801f04243318c6b0ba601040a983410676003c16b807e808304842e98190805700ac020400380062292022c00300870014017403b80060efa00bc7bf0f0209c404840138076004a00ac015002d004e0098d90807f004c2ce403d8026026a01dc013189d00de00a89e08067004c068401580260052018c07b2ace212464d402b802600ac04a402f8026011a015cfdd051607347ee80050026033402f4025800600941f5402380061d72008c0030dda36ac553800b07ea126c599803f0021005e4f0869d002d000600084e08027013c00280010c22004a006cc6907da007a004c71b0007013c00a8003001212b46348059001a2edc011400d801212b40018c690dba013c02a82e9002a016400686bb10ce1f6401582b3039602bc219402b8006543c027801500b21b7435d87d916860aba011c00300a5002602580088017042c21b8e908013001400186130025000e006800300961b74004800d0c621c3c02b84390d2a263c048878107a5002600680092a520f4a004c6dd0016013c00a800d0d4612940ee80f129ba1a642a68545083a1e041c280230e2620ec0e5859304e20f2431c863701623104002822919a616245f480090b3a0144b324023801a30a2005c04f002a003435d800b0dba012c0ba83d280170034001d76700960f4a000c001013e000c1f48000800702240058001001a20ac37e80032d1e0492005d6fb0001000e50d8001800600140008275090208bc0188033019e0f740054003800a0004256804f007a0424131800317d609d4240822f194e312433887048007000c1ee8032800700140008109095a3f844ac897d009e00f4431802307b21a1c13a80028047013c01e84ad17b209d4240822f18ca021c61c4003895a3f844aa89892662254c479895b0b62098c37e80f907de2034983827b0fa207440ec8bab016e02749b580370262047c06080d7110a016c95488df1d6633dc1b580028017215c256804f007a04246308c4319421b443e883ef193e058446d807512f21dec3be88f3191a31544f78baa80035dec000800b095a022402783972ea60f9c17d872a80175dec00281ef0dfa0034000802b0046002c287802f000e0ce4b7985b900923802017c6fd0185002e1f3802300560004136800b045e00bc0898a4f00f200d40e6400b800a09b411981db03c2065401d800a80471bf4011402b8dfa00ac011c02306920fda017c6fd00d500ae01a8001001a001413686fd005e044c0e68bd108f200ac527822f00f100be37e8043069600bc0a040438dfa29f2017c005005e010c13686fd129209b414081130192031c022943700da26fa022c6fd17e9010e021802f1436011404486fd2a362fd404694370aaa05dc0908e36808b010c0178a1b0dfa40740448bf50806314ca6a94370052155409a80b502ee38da021ca1b15a500be50d86fd009e0734002802f0d86308a016c1e30241009e01382d105a63fba013cfc305aa486200ec52303a9002681e800d01c1001e3dc85b30f72001c1a580ab0d09001e003801d09c1001e00387ff0c9e182c3dc97650c0e1f1c00e80091646004c0688062803b007405540078ffe193c30587b92eca181c3e380070c6600b4021935d195a08ac5078c6f022215940b585e126361a1401380cb00ba015400687150089010e29a9540805b1ffc327860b0f725d9430387c704aa4a1c5e78226804b00b432a8025009e005403893be805b00e40068025800a0094433804f257600b201cc98d0115009601a91cc801b0094002801300620032012c031164600942568031000a02ea012c70f00c1002e606800b0106021458d8089169d002e0218d3d181a01bc027803900860094009809b0016339458d826901262d3c7978067021a08f40398ceb2c9203740514073809e4d740514067809e2c6c448929d1146256497b80d3196e33ac033891a80df339401c8ce7099a004c2708089042225145a74043981a33a4021806f19ca013c58d80830cea00e44308269063217b406b80d912ae30fc46792b9052a0b6c4c68d5680df010c012c04f0049010e0398ce71a063034021808900dd010e6728ce900722d3c05382672d92010c58d407399ce1334672406f80720282030c7c513ee007202fc07d002501662fe860d0d2e128a029c00523610116009810500710086a9480f6803b014c010898d000a00740098e43291e013c331958d1f363ea40688f2f08ee31dc02287f71f55014e01087c519610086002801d1c861f1401084391f39008633180210c2d00b658c80128043011402786ed0c661eec02987e926ba219c0168829293e50949da97230fb61f64329841f06720d4400080591832008202cc0930382213419881ed098d00860108bfb05125b32010c29307960834010805f026213246e38627224500b643386330f76201c016404580a6011402c80350e39016643386330f76202401640458f76568c3dd835106960114298912680a7014c037804f00b247440308471001a004a030c34b00c101be02c86c300121e5440e91d123761194030c339000201641a891d1234e4654852837109b9016640d86c3009e003440d86370f7a38d43618117009e004c1a8853123960092029c7bb0c6e5d9415886c4808f2c8c05040438da2084201ec05918e6011c02985b5193a00f40218b5902a6097c1d283fd2df6) (ReplayFast.packedGroup 4 0x5005e0004007800280031c5c1e9800d000e00042cf40078e2e00441e9800d000e124400540078012004c9bf800d00221c5c0028d33000e5b3a009c0110001002638b804d001a12440044011801a003c009801f0922001438b8bf4801f00d4005c013003d001e1c58bc8800300140178001000721bc0114001808600e4021800d0dba21bc0128003000e00140228019131a426c0978b81049200cc005837f084a00540e585650196159c59f88930002287c01f802901723cba005d2db10f61592001c003000a00bc4c680690ac9000e96d8005005e0cf484d400180020e5c76e809300061844005827706f5002e0008edd000618440498397004e00ba001c86f000600340108cde80030e5c1de80450f2e00041f6803d004a21bc097848303960014019800b0a1e155400780770056224cb3a849100520192007c555072e04bc019886f01260ef476e8199007654a41758031001e319c1c380108017024c1cb800110de009401e83ed00160664b2c8edd0f2e159c00d8015839600dc00a87e1002d006e1cb92db008a00940978033008204842e9952306820cec939906d24ea43cc00e801a8017002c33183971dba0004049803b025e00cca94800f808a35da005c663072e4b6c76e8b4f0002009401d812f006654a404995e3005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37990 : (runProg 6 (evenMask 217) (s37990,get4 s37990 0) p37990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3201,Z6882,(R u1 Z3 1)⟩,⟨Z692,Z4120,Z7628,Z692⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5249 u84 84) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2528 113),Z6208,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u36 Z159 36),Z3327,Z7055,(R u36 Z159 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4368,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1948,(R (R Z5397 u22 22) u86 86),Z1948,Z1948⟩,⟨(R (R Z2696 u84 84) u100 100),Z6459,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z366,Z3620,Z7176,Z366⟩,⟨Z1168,(R (R Z4784 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2122,(R (R Z5813 u102 102) u112 112),Z2122,Z2122⟩,⟨Z2882,Z6660,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z519 15),Z3831,Z7436,(R u15 Z519 15)⟩,⟨(R Z1388 u95 95),(R Z5053 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2338,Z6035,Z2338,Z2338⟩,⟨(R u63 Z3031 63),Z6776,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3223,Z6916,(R u65 Z28 65)⟩,⟨Z717,(R (R (R Z4189 u22 22) u84 84) u86 86),Z7685,Z717⟩,⟨(R Z1812 u100 100),(R Z5295 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6279,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3432,(R Z7089 u88 88),(R u1 Z206 1)⟩,⟨Z960,(R Z4610 u102 102),Z960,Z960⟩,⟨Z2022,(R (R (R Z5414 u22 22) u86 86) u112 112),Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z6503,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z401,Z3665,(R Z7212 u88 88),Z401⟩,⟨Z1235,(R (R Z4872 u102 102) u112 112),Z1235,Z1235⟩,⟨Z2155,(R Z5847 u112 112),Z2155,Z2155⟩,⟨(R Z2911 u88 88),Z6708,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z568,Z3879,(R Z7509 u88 88),Z568⟩,⟨Z1430,(R (R Z5083 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2356,Z6072,Z2356,Z2356⟩,⟨(R Z3092 u44 44),(R Z6799 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u127 Z3248 127),Z6968,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z737 15),(R Z4244 u84 84),Z7773,(R u15 Z737 15)⟩,⟨Z1875,(R (R Z5321 u22 22) u86 86),Z1875,Z1875⟩,⟨(R u49 Z2595 49),Z6343,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3495,Z7117,(R Z270 u22 22)⟩,⟨Z979,(R Z4678 u112 112),Z979,Z979⟩,⟨(R u36 Z2041 36),(R Z5643 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6580,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3721,Z7287,(R u65 Z446 65)⟩,⟨(R u90 Z1322 90),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2212 u44 44),Z5956,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2958 113),Z6728,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z608,(R (R Z3986 u22 22) u86 86),(R Z7548 u88 88),Z608⟩,⟨Z1478,(R Z5174 u112 112),Z1478,Z1478⟩,⟨Z2380,Z6112,Z2380,Z2380⟩,⟨Z3115,Z6821,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3270 63),Z7015,(R u65 Z117 65)⟩,⟨(R u15 Z760 15),(R (R Z4288 u22 22) u86 86),Z7816,(R u15 Z760 15)⟩,⟨(R u34 Z1925 34),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2645,(R Z6392 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z318 15),Z3557,Z7150,(R u15 Z318 15)⟩,⟨(R Z1046 u22 22),Z4732,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5796 u102 102),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z2846 127),Z6620,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3765,Z7340,(R u90 Z488 90)⟩,⟨(R u90 Z1338 90),(R Z5022 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z5999,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u90 Z2998 90),Z6748,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4056 u84 84),Z7577,(R u79 Z648 79)⟩,⟨(R u96 Z1530 96),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),Z6853,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3210,Z6888,(R u1 Z9 1)⟩,⟨Z702,(R (R Z4128 u22 22) u86 86),Z7632,Z702⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5257 u84 84),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u113 Z2532 113),Z6220,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z172,Z3376,Z7073,Z172⟩,⟨(R (R Z886 u22 22) u26 26),Z4452,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1989,(R (R Z5401 u22 22) u86 86),Z1989,Z1989⟩,⟨Z2700,Z6467,Z2700,Z2700⟩⟩,⟨⟨Z376,Z3637,Z7184,Z376⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4791 u22 22) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2133,Z5817,Z2133,Z2133⟩,⟨Z2886,Z6668,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z539 79),Z3847,Z7465,(R u79 Z539 79)⟩,⟨(R Z1393 u95 95),(R Z5068 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2343,Z6043,Z2343,Z2343⟩,⟨(R u127 Z3049 127),Z6782,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3227,(R Z6932 u88 88),(R u65 Z32 65)⟩,⟨Z721,(R Z4196 u84 84),Z7704,Z721⟩,⟨Z1817,(R Z5304 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2548 49),Z6287,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3452,(R Z7094 u88 88),(R u65 Z226 65)⟩,⟨(R Z965 u84 84),Z4625,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2028,(R Z5480 u102 102),Z2028,Z2028⟩,⟨Z2761,Z6519,Z2761,Z2761⟩⟩,⟨⟨(R Z405 u88 88),Z3672,Z7226,(R Z405 u88 88)⟩,⟨(R u90 Z1264 90),(R Z4879 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2166 108),(R Z5857 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2926 49),Z6714,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z589 u44 44),Z3883,(R Z7520 u88 88),(R Z589 u44 44)⟩,⟨(R u96 Z1439 96),(R (R Z5087 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2360,Z6087,Z2360,Z2360⟩,⟨(R Z3097 u44 44),(R Z6804 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3253 127),Z6983,(R u65 Z66 65)⟩,⟨(R u79 Z743 79),(R (R Z4254 u22 22) u86 86),Z7793,(R u79 Z743 79)⟩,⟨(R Z1892 u33 33),(R (R Z5326 u22 22) u86 86),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2607 49),(R Z6356 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z284,Z3501,Z7124,Z284⟩,⟨Z983,Z4692,Z983,Z983⟩,⟨Z2045,(R Z5679 u102 102),Z2045,Z2045⟩,⟨Z2806,Z6592,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z3741,Z7295,(R u65 Z452 65)⟩,⟨(R u90 Z1326 90),(R (R Z4937 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2219 108),Z5964,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2976,(R Z6734 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z612,(R Z4016 u102 102),(R Z7553 u88 88),Z612⟩,⟨Z1491,Z5182,Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u112 112),Z6124,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3124,Z6827,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u96 Z3294 96) 127),Z7021,(R u65 Z128 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4298 u22 22) u86 86) u112 112),Z7828,(R u15 Z767 15)⟩,⟨(R u34 Z1931 34),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u36 Z2655 36),(R Z6400 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3572,Z7156,(R u79 Z334 79)⟩,⟨(R Z1070 u86 86),(R Z4751 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,(R Z5800 u102 102),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6628,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3774,Z7350,(R u90 Z497 90)⟩,⟨Z1343,(R Z5028 u102 102),Z1343,Z1343⟩,⟨Z2295,Z6007,Z2295,Z2295⟩,⟨(R u90 Z3006 90),Z6753,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4064,Z7587,(R u79 Z659 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R Z2477 u44 44),Z6163,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3177,Z6861,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3214,Z6898,(R u65 Z20 65)⟩,⟨Z707,Z4160,Z7658,Z707⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R (R Z5281 u84 84) u102 102) u112 112),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2536 113),Z6228,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3394,Z7078,(R (R Z190 u84 84) u100 100)⟩,⟨(R u90 Z910 90),Z4484,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2004,(R (R Z5406 u22 22) u86 86),Z2004,Z2004⟩,⟨(R u49 Z2719 49),Z6481,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z380,Z3644,Z7200,Z380⟩,⟨Z1188,(R (R (R Z4795 u22 22) u86 86) u112 112),Z1188,Z1188⟩,⟨(R u34 Z2141 34),Z5825,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2897,Z6692,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z550 79),Z3858,(R Z7492 u88 88),(R u79 Z550 79)⟩,⟨Z1404,(R Z5072 u84 84),Z1404,Z1404⟩,⟨Z2348,Z6052,Z2348,Z2348⟩,⟨(R u127 Z3057 127),Z6790,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3234 63),(R Z6948 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z727 15),(R (R Z4220 u84 84) u102 102),Z7710,(R u15 Z727 15)⟩,⟨(R u36 Z1828 36),(R Z5310 u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2568 113),(R Z6296 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3460,Z7101,(R u65 Z237 65)⟩,⟨Z971,Z4638,Z971,Z971⟩,⟨Z2032,Z5507,Z2032,Z2032⟩,⟨(R Z2776 u22 22),Z6524,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3697,Z7236,(R u1 Z414 1)⟩,⟨Z1287,(R Z4894 u112 112),Z1287,Z1287⟩,⟨(R u108 Z2174 108),(R Z5865 u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2940 113),Z6718,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z595 108),(R Z3906 u84 84),(R Z7536 u88 88),(R u108 Z595 108)⟩,⟨Z1456,Z5137,Z1456,Z1456⟩,⟨Z2364,Z6095,Z2364,Z2364⟩,⟨Z3106,Z6810,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3258 127),Z7002,Z88⟩,⟨(R u79 Z748 79),(R (R Z4264 u22 22) u86 86),Z7799,(R u79 Z748 79)⟩,⟨(R Z1897 u33 33),(R (R Z5345 u22 22) u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2622 113),(R Z6371 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3517,Z7138,(R (R Z297 u86 86) u102 102)⟩,⟨Z987,Z4704,Z987,Z987⟩,⟨(R u36 Z2049 36),Z5699,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z470,Z3756,(R Z7309 u88 88),Z470⟩,⟨(R u90 Z1330 90),(R (R Z4944 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2230,(R Z5976 u88 88),Z2230,Z2230⟩,⟨(R Z2988 u26 26),Z6739,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4034 u112 112),(R Z7561 u88 88),(R u15 Z621 15)⟩,⟨(R Z1496 u95 95),Z5190,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2399 u102 102),Z6136,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3128 63),Z6832,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z141,Z3317,Z7034,Z141⟩,⟨(R u79 Z789 79),(R (R Z4304 u22 22) u86 86),Z7841,(R u79 Z789 79)⟩,⟨(R u34 Z1935 34),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2665,Z6420,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z343 79),Z3585,Z7162,(R u79 Z343 79)⟩,⟨Z1075,(R (R Z4775 u84 84) u102 102),Z1075,Z1075⟩,⟨(R Z2107 u33 33),(R Z5804 u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2866,Z6640,Z2866,Z2866⟩⟩,⟨⟨(R u90 Z502 90),Z3814,Z7374,(R u90 Z502 90)⟩,⟨Z1364,Z5035,Z1364,Z1364⟩,⟨Z2318,Z6019,Z2318,Z2318⟩,⟨(R u90 Z3011 90),Z6761,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z676,(R Z4088 u102 102),Z7604,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5218 u84 84) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z6176,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3188,Z6867,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3219,(R Z6903 u88 88),(R u65 Z24 65)⟩,⟨Z713,(R Z4176 u112 112),Z7670,Z713⟩,⟨Z1783,(R Z5289 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3415,(R Z7083 u88 88),Z194⟩,⟨Z926,(R Z4593 u102 102),Z926,Z926⟩,⟨Z2010,(R (R Z5410 u22 22) u86 86),Z2010,Z2010⟩,⟨(R u113 Z2733 113),Z6488,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z392,Z3654,(R Z7206 u88 88),Z392⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4868 u102 102),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u34 Z2145 34),(R Z5834 u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2907 u88 88),Z6700,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3866,(R Z7500 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1423 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2352,Z6060,Z2352,Z2352⟩,⟨Z3068,(R Z6794 u88 88),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3239 63),(R Z6955 u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z732 15),(R Z4236 u84 84),Z7727,(R u15 Z732 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5315 u22 22) u86 86),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2574 113),Z6328,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z249,Z3488,Z7107,Z249⟩,⟨Z975,(R Z4658 u112 112),Z975,Z975⟩,⟨(R u36 Z2037 36),(R (R Z5621 u102 102) u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2781,Z6572,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3704,Z7258,(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),(R Z4912 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2187 u98 98),(R Z5871 u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2952 113),Z6723,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z602,Z3976,(R Z7542 u88 88),Z602⟩,⟨Z1468,(R (R Z5161 u102 102) u112 112),Z1468,Z1468⟩,⟨Z2368,Z6103,Z2368,Z2368⟩,⟨(R u108 Z3111 108),Z6815,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3265 63),Z7009,(R u1 Z100 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7805,(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),(R (R Z5350 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6380 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3536,Z7143,(R u15 Z308 15)⟩,⟨Z994,(R Z4716 u112 112),Z994,Z994⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5789 u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z2834 127),Z6608,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3761,(R Z7319 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1334 90),(R (R Z4949 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2278 108),Z5985,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z2992,Z6744,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),Z4044,(R Z7565 u88 88),(R u15 Z634 15)⟩,⟨Z1510,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6144,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3153 127),Z6837,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z152,Z3323,(R Z7039 u88 88),Z152⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4312 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1941 34),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2678,Z6439,Z2678,Z2678⟩⟩,⟨⟨Z353,Z3595,Z7170,Z353⟩,⟨Z1145,(R (R Z4780 u84 84) u112 112),Z1145,Z1145⟩,⟨Z2112,(R Z5809 u102 102),Z2112,Z2112⟩,⟨Z2875,Z6648,Z2875,Z2875⟩⟩,⟨⟨Z512,Z3826,Z7396,Z512⟩,⟨Z1375,(R Z5043 u112 112),Z1375,Z1375⟩,⟨Z2327,Z6027,Z2327,Z2327⟩,⟨(R u63 Z3023 63),Z6766,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z688,Z4104,Z7617,Z688⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5239 u84 84),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6200,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3196,Z6878,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3203,Z6883,(R u1 Z4 1)⟩,⟨Z693,(R Z4124 u84 84),Z7629,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5254 u84 84) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6211,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u36 Z160 36),Z3352,Z7067,(R u36 Z160 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4436 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R (R Z5398 u22 22) u86 86),Z1977,Z1977⟩,⟨(R (R Z2697 u84 84) u100 100),Z6460,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z369,Z3632,Z7177,Z369⟩,⟨Z1171,(R (R Z4786 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2125,(R Z5814 u102 102),Z2125,Z2125⟩,⟨Z2883,Z6663,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z524 15),Z3832,Z7441,(R u15 Z524 15)⟩,⟨(R Z1389 u95 95),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2339,Z6036,Z2339,Z2339⟩,⟨(R u63 Z3036 63),Z6778,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3224,Z6921,(R u65 Z29 65)⟩,⟨Z718,(R (R (R Z4190 u22 22) u84 84) u86 86),Z7686,Z718⟩,⟨(R Z1813 u100 100),(R Z5296 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2545 49),Z6280,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3434,(R Z7091 u88 88),(R u1 Z213 1)⟩,⟨Z961,(R Z4616 u102 102),Z961,Z961⟩,⟨Z2024,(R (R Z5415 u22 22) u86 86),Z2024,Z2024⟩,⟨Z2753,Z6504,Z2753,Z2753⟩⟩,⟨⟨(R Z402 u88 88),Z3666,(R Z7213 u88 88),(R Z402 u88 88)⟩,⟨(R Z1259 u26 26),(R Z4873 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u34 Z2156 34),(R Z5849 u112 112),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2912,Z6711,Z2912,Z2912⟩⟩,⟨⟨Z579,Z3880,(R Z7515 u88 88),Z579⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2357,Z6075,Z2357,Z2357⟩,⟨(R Z3094 u44 44),(R Z6800 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3249 127),Z6970,(R u65 Z62 65)⟩,⟨(R u15 Z739 15),(R Z4246 u84 84),Z7779,(R u15 Z739 15)⟩,⟨Z1879,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1879,Z1879⟩,⟨(R u49 Z2597 49),Z6344,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3496,Z7119,(R Z272 u22 22)⟩,⟨Z980,(R Z4680 u112 112),Z980,Z980⟩,⟨(R u36 Z2042 36),(R Z5647 u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6587,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7290,(R u65 Z447 65)⟩,⟨(R u90 Z1323 90),(R Z4929 u84 84),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2214 u44 44),Z5959,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2961,Z6729,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z3988 u22 22) u86 86),(R Z7549 u88 88),(R u108 Z609 108)⟩,⟨Z1480,Z5177,Z1480,Z1480⟩,⟨Z2381,(R Z6115 u88 88),Z2381,Z2381⟩,⟨(R u108 Z3116 108),Z6822,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3272 63),Z7018,(R u65 Z118 65)⟩,⟨(R u15 Z762 15),(R (R Z4290 u22 22) u86 86),Z7817,(R u15 Z762 15)⟩,⟨Z1927,(R (R Z5360 u22 22) u86 86),Z1927,Z1927⟩,⟨Z2647,(R Z6395 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z320 15),Z3559,Z7151,(R u15 Z320 15)⟩,⟨(R Z1048 u22 22),(R (R Z4735 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z5797 u102 102),Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6623,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3769,Z7344,(R u90 Z491 90)⟩,⟨(R u90 Z1339 90),(R Z5023 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6000,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u90 Z3001 90),Z6749,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4057 u22 22) u86 86),Z7584,(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),Z6854,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,Z6893,(R u1 Z12 1)⟩,⟨Z704,Z4132,Z7652,Z704⟩,⟨(R u36 (R u34 Z1724 34) 36),(R (R Z5277 u84 84) u102 102),(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨(R u113 Z2533 113),Z6223,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z178,Z3378,Z7074,Z178⟩,⟨(R Z887 u22 22),Z4460,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1990,(R (R Z5402 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u49 Z2701 49),Z6468,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z377,Z3639,Z7185,Z377⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4792 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2134,(R Z5819 u112 112),Z2134,Z2134⟩,⟨Z2888,Z6671,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z543 79),Z3848,Z7471,(R u79 Z543 79)⟩,⟨Z1394,(R (R Z5069 u84 84) u112 112),Z1394,Z1394⟩,⟨Z2344,Z6044,Z2344,Z2344⟩,⟨(R u127 Z3050 127),Z6784,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3228,Z6939,(R u65 Z34 65)⟩,⟨Z722,(R Z4202 u84 84),Z7705,Z722⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R Z5307 u84 84) u112 112),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6288,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3454,Z7098,(R u65 Z227 65)⟩,⟨(R Z966 u84 84),Z4628,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R Z5484 u112 112),Z2029,Z2029⟩,⟨Z2767,Z6520,Z2767,Z2767⟩⟩,⟨⟨Z406,Z3680,Z7231,Z406⟩,⟨(R u90 Z1265 90),(R Z4885 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2168,(R Z5859 u112 112),Z2168,Z2168⟩,⟨(R u49 Z2929 49),Z6715,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3885,(R Z7521 u88 88),(R Z590 u44 44)⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨Z2361,Z6088,Z2361,Z2361⟩,⟨Z3099,(R Z6805 u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3254 127),Z6985,(R u65 Z67 65)⟩,⟨(R u79 Z744 79),(R (R Z4256 u22 22) u86 86),Z7794,(R u79 Z744 79)⟩,⟨(R Z1893 u33 33),(R (R Z5340 u22 22) u86 86),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2608 49),(R Z6360 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3503,Z7125,(R Z294 u86 86)⟩,⟨Z984,(R Z4694 u112 112),Z984,Z984⟩,⟨Z2046,(R Z5694 u112 112),Z2046,Z2046⟩,⟨(R u63 Z2808 63),Z6595,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z455,Z3742,Z7305,Z455⟩,⟨(R u90 Z1327 90),(R (R Z4939 u22 22) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2223 108),Z5967,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2977,Z6735,Z2977,Z2977⟩⟩,⟨⟨Z618,Z4018,(R Z7554 u88 88),Z618⟩,⟨Z1493,(R Z5183 u112 112),Z1493,Z1493⟩,⟨(R (R Z2396 u102 102) u112 112),Z6125,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3125 63),Z6828,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3295 127),Z7026,(R u65 Z129 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4300 u22 22) u86 86) u112 112),Z7830,(R u79 Z785 79)⟩,⟨Z1932,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1932,Z1932⟩,⟨Z2658,Z6415,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z335 79),Z3575,Z7157,(R u79 Z335 79)⟩,⟨(R Z1071 u86 86),(R (R Z4752 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,(R Z5801 u102 102),Z2096,Z2096⟩,⟨Z2855,Z6631,Z2855,Z2855⟩⟩,⟨⟨Z498,Z3794,Z7367,Z498⟩,⟨Z1357,Z5029,Z1357,Z1357⟩,⟨Z2300,Z6008,Z2300,Z2300⟩,⟨(R u90 Z3007 90),Z6756,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4072,Z7598,(R u79 Z660 79)⟩,⟨(R u96 Z1542 96),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2478,Z6164,Z2478,Z2478⟩,⟨Z3182,Z6862,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3215,Z6899,(R u65 Z21 65)⟩,⟨Z708,Z4168,Z7659,Z708⟩,⟨Z1765,(R (R Z5284 u84 84) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6231,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3395,Z7079,(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),Z4492,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2006,(R (R Z5407 u22 22) u86 86),Z2006,Z2006⟩,⟨(R u113 Z2727 113),Z6483,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z383,Z3645,(R Z7202 u88 88),Z383⟩,⟨Z1189,(R (R Z4796 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2142,(R Z5828 u112 112),Z2142,Z2142⟩,⟨Z2899,Z6695,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z551 79),Z3860,(R Z7494 u88 88),(R u79 Z551 79)⟩,⟨Z1414,(R (R Z5073 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2349,Z6055,Z2349,Z2349⟩,⟨(R u127 Z3061 127),Z6791,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3235 63),(R Z6950 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z728 15),(R Z4224 u84 84),Z7715,(R u15 Z728 15)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5311 u84 84),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u113 Z2569 113),Z6307,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3463,Z7103,(R u65 Z238 65)⟩,⟨Z972,Z4640,Z972,Z972⟩,⟨Z2034,(R Z5589 u102 102),Z2034,Z2034⟩,⟨(R Z2777 u22 22),Z6528,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3699,Z7240,(R u1 Z415 1)⟩,⟨(R u90 Z1315 90),(R Z4898 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2175 108),Z5867,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2943 113),Z6719,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z599,(R (R Z3910 u22 22) u86 86),(R Z7537 u88 88),Z599⟩,⟨Z1464,(R Z5158 u102 102),Z1464,Z1464⟩,⟨Z2365,Z6096,Z2365,Z2365⟩,⟨(R u108 Z3107 108),Z6811,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3260 127),Z7006,(R u1 Z89 1)⟩,⟨(R u79 Z750 79),(R (R Z4266 u22 22) u86 86),Z7800,(R u79 Z750 79)⟩,⟨Z1911,(R (R Z5346 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2623 113),(R Z6372 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3521,Z7139,(R (R Z298 u86 86) u102 102)⟩,⟨Z988,Z4708,Z988,Z988⟩,⟨Z2050,Z5705,Z2050,Z2050⟩,⟨(R u63 Z2821 63),Z6603,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z472,Z3758,(R Z7313 u88 88),Z472⟩,⟨(R u90 Z1331 90),(R (R Z4945 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2241,Z5979,Z2241,Z2241⟩,⟨(R Z2989 u26 26),Z6740,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4036 u112 112),(R Z7562 u88 88),(R u15 Z622 15)⟩,⟨(R Z1497 u95 95),Z5192,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6139,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3140 63),Z6833,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z146,Z3318,Z7035,Z146⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4306 u22 22) u86 86),Z7849,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u34 Z1936 34),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u36 Z2666 36),Z6423,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3589,Z7167,(R u79 Z344 79)⟩,⟨Z1129,(R Z4776 u84 84),Z1129,Z1129⟩,⟨(R Z2108 u33 33),(R Z5806 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2871,Z6643,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z504 90),Z3816,Z7380,(R u90 Z504 90)⟩,⟨Z1366,Z5037,Z1366,Z1366⟩,⟨Z2319,Z6020,Z2319,Z2319⟩,⟨Z3012,Z6762,Z3012,Z3012⟩⟩,⟨⟨Z677,Z4092,Z7609,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5220 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6180 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3190,Z6868,Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3220,Z6905,(R u65 Z25 65)⟩,⟨Z714,Z4180,Z7677,Z714⟩,⟨(R Z1791 u33 33),(R Z5290 u84 84),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2541,Z6267,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z195 1),Z3417,(R Z7084 u88 88),(R u1 Z195 1)⟩,⟨Z937,(R Z4604 u102 102),Z937,Z937⟩,⟨Z2015,(R (R Z5411 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u113 Z2738 113),Z6491,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z394,Z3656,(R Z7207 u88 88),Z394⟩,⟨(R Z1205 u22 22),(R Z4869 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2146,Z5838,Z2146,Z2146⟩,⟨(R Z2908 u88 88),Z6703,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z562,Z3868,(R Z7503 u88 88),Z562⟩,⟨(R u90 Z1424 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2353,Z6067,Z2353,Z2353⟩,⟨Z3071,(R Z6795 u88 88),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u63 Z3241 63),(R Z6956 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z734 15),(R (R Z4238 u84 84) u112 112),Z7730,(R u15 Z734 15)⟩,⟨Z1871,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2576 113),Z6336,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z251,Z3489,Z7112,Z251⟩,⟨Z976,(R Z4660 u112 112),Z976,Z976⟩,⟨Z2038,(R Z5628 u112 112),Z2038,Z2038⟩,⟨Z2790,Z6575,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3706,Z7262,(R u65 Z437 65)⟩,⟨(R u90 Z1319 90),Z4916,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u113 Z2953 113),Z6724,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z604 108),Z3980,(R Z7543 u88 88),(R u108 Z604 108)⟩,⟨Z1470,(R Z5164 u102 102),Z1470,Z1470⟩,⟨Z2369,Z6104,Z2369,Z2369⟩,⟨Z3112,Z6816,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3266 63),Z7012,(R u1 Z104 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4280 u22 22) u86 86) u102 102),Z7812,(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1920 u102 102),(R (R Z5351 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),(R Z6387 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3543,Z7144,(R u15 Z309 15)⟩,⟨Z995,(R Z4718 u112 112),Z995,Z995⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5790 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2837 127),Z6615,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3762,Z7331,(R Z484 u26 26)⟩,⟨(R u90 Z1335 90),(R (R Z4950 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2284 108),Z5987,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z2994,Z6745,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z645 79),Z4048,(R Z7566 u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6147,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3154 127),Z6838,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3324,Z7049,(R u36 Z154 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4320,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1942 34),(R (R Z5394 u22 22) u86 86),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2684,Z6440,Z2684,Z2684⟩⟩,⟨⟨Z356,Z3596,Z7171,Z356⟩,⟨Z1148,(R Z4781 u84 84),Z1148,Z1148⟩,⟨Z2115,(R Z5810 u102 102),Z2115,Z2115⟩,⟨Z2877,Z6651,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z513 15),Z3828,Z7420,(R u15 Z513 15)⟩,⟨Z1376,Z5044,Z1376,Z1376⟩,⟨Z2328,Z6028,Z2328,Z2328⟩,⟨(R u63 Z3024 63),Z6767,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,(R Z4108 u112 112),Z7620,Z689⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5242 u84 84),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),Z6203,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3197,Z6879,Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3208,Z6886,(R u1 Z5 1)⟩,⟨Z694,(R (R Z4125 u22 22) u86 86),Z7630,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6212,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3372,(R Z7068 u88 88),(R u36 Z161 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4440,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1978,Z1978⟩,⟨(R (R Z2698 u84 84) u100 100),Z6463,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z372,Z3633,Z7180,Z372⟩,⟨Z1174,(R (R Z4787 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2130,(R Z5815 u102 102),Z2130,Z2130⟩,⟨Z2884,Z6664,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z525 15),Z3842,Z7458,(R u15 Z525 15)⟩,⟨(R Z1390 u95 95),(R Z5060 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2340,Z6039,Z2340,Z2340⟩,⟨(R u63 Z3037 63),(R Z6779 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3225,Z6925,(R u65 Z30 65)⟩,⟨Z719,(R (R (R Z4192 u22 22) u84 84) u86 86),Z7702,Z719⟩,⟨(R Z1814 u100 100),(R Z5297 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2546 49),Z6283,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3437,(R Z7092 u88 88),(R u65 Z221 65)⟩,⟨Z963,(R Z4617 u102 102),Z963,Z963⟩,⟨Z2025,(R (R Z5416 u22 22) u86 86),Z2025,Z2025⟩,⟨Z2755,Z6507,Z2755,Z2755⟩⟩,⟨⟨(R Z403 u88 88),Z3668,(R Z7214 u88 88),(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),(R Z4875 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2163 108),(R Z5853 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2920 49),Z6712,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3881,(R Z7518 u88 88),(R Z587 u44 44)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5085 u22 22) u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2358,Z6079,Z2358,Z2358⟩,⟨(R Z3095 u44 44),(R Z6802 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3250 127),Z6975,(R u65 Z63 65)⟩,⟨(R u15 Z741 15),(R Z4248 u84 84),Z7781,(R u15 Z741 15)⟩,⟨Z1880,(R (R Z5324 u22 22) u86 86),Z1880,Z1880⟩,⟨(R u49 Z2598 49),Z6347,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3498,Z7120,(R Z273 u22 22)⟩,⟨Z981,Z4684,Z981,Z981⟩,⟨(R u36 Z2043 36),(R (R Z5676 u102 102) u112 112),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6588,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3735,Z7291,(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),(R Z4931 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2217 108),Z5960,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2965,Z6730,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z610 108),Z3992,(R Z7550 u88 88),(R u108 Z610 108)⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨Z2384,(R Z6116 u88 88),Z2384,Z2384⟩,⟨(R u108 Z3117 108),Z6825,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3291 127),Z7019,(R u65 Z126 65)⟩,⟨(R u15 Z763 15),(R (R Z4292 u22 22) u86 86),Z7820,(R u15 Z763 15)⟩,⟨(R u34 Z1929 34),(R (R Z5361 u22 22) u86 86),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2652,(R Z6396 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z328 79),Z3560,Z7152,(R u79 Z328 79)⟩,⟨Z1063,Z4745,Z1063,Z1063⟩,⟨Z2084,(R (R Z5798 u102 102) u112 112),Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6624,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3771,Z7345,(R u90 Z495 90)⟩,⟨(R u90 Z1340 90),(R Z5024 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6003,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3002,(R Z6750 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4058 u22 22) u86 86),Z7585,(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2475 u44 44),Z6159,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3166 127),Z6855,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3212,Z6895,(R (R u1 Z18 1) u33 33)⟩,⟨Z705,Z4140,Z7653,Z705⟩,⟨(R u36 (R u34 Z1725 34) 36),(R (R Z5278 u84 84) u102 102),(R u36 (R u34 Z1725 34) 36),(R u36 (R u34 Z1725 34) 36)⟩,⟨(R u113 Z2534 113),Z6224,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3380,Z7075,(R Z188 u84 84)⟩,⟨(R Z888 u26 26),Z4464,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2001,(R (R (R Z5404 u22 22) u86 86) u112 112),Z2001,Z2001⟩,⟨(R u49 Z2706 49),Z6479,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z378,Z3641,Z7186,Z378⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4793 u22 22) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2135,Z5823,Z2135,Z2135⟩,⟨Z2891,Z6672,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z544 79),Z3849,Z7486,(R u79 Z544 79)⟩,⟨Z1402,(R Z5070 u84 84),Z1402,Z1402⟩,⟨Z2345,(R Z6047 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3051 127),Z6785,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨Z35,Z3229,(R Z6946 u88 88),Z35⟩,⟨Z723,(R Z4204 u84 84),Z7708,Z723⟩,⟨(R u36 (R u34 Z1821 34) 36),(R (R Z5308 u84 84) u112 112),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 Z2550 49),Z6291,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,Z7099,(R u65 Z232 65)⟩,⟨(R Z967 u84 84),(R Z4634 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨Z2774,Z6521,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z3683,Z7234,(R u1 Z408 1)⟩,⟨(R u90 Z1267 90),Z4888,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2169,(R Z5863 u112 112),Z2169,Z2169⟩,⟨(R u49 Z2930 49),Z6716,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3886,(R Z7531 u88 88),(R Z591 u44 44)⟩,⟨Z1452,(R Z5118 u102 102),Z1452,Z1452⟩,⟨Z2362,Z6091,Z2362,Z2362⟩,⟨(R u108 Z3100 108),Z6807,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3255 127),Z6989,(R u65 Z69 65)⟩,⟨(R u79 Z746 79),(R (R Z4261 u22 22) u86 86),Z7795,(R u79 Z746 79)⟩,⟨(R Z1894 u33 33),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2610 49),(R Z6367 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3505,Z7127,(R Z295 u102 102)⟩,⟨Z985,(R Z4696 u112 112),Z985,Z985⟩,⟨(R u36 Z2047 36),Z5697,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2811 63),Z6596,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z3745,(R Z7307 u88 88),Z459⟩,⟨(R u90 Z1328 90),(R (R Z4940 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2224 108),Z5971,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2986,Z6736,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z619 15),Z4020,(R Z7555 u88 88),(R u15 Z619 15)⟩,⟨(R Z1494 u95 95),Z5186,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2397 u112 112),Z6128,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3126 63),Z6830,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 (R u96 Z3297 96) 127),Z7031,(R u65 Z130 65)⟩,⟨(R u79 Z786 79),(R (R Z4301 u22 22) u86 86),Z7831,(R u79 Z786 79)⟩,⟨Z1933,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1933,Z1933⟩,⟨(R u36 Z2663 36),Z6416,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3578,Z7159,(R u79 Z340 79)⟩,⟨(R Z1072 u86 86),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2104 u33 33),(R Z5802 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2859,Z6632,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z499 90),Z3810,Z7368,(R u90 Z499 90)⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨Z2312,Z6015,Z2312,Z2312⟩,⟨(R u90 Z3009 90),Z6757,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z669,Z4076,Z7602,Z669⟩,⟨(R u90 Z1545 90),(R (R Z5213 u84 84) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2479 u44 44),Z6167,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3184,Z6865,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3217,Z6900,(R u65 Z22 65)⟩,⟨Z710,Z4169,Z7664,Z710⟩,⟨(R u36 Z1770 36),(R Z5285 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2538 113),Z6232,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3399,Z7081,(R (R Z192 u84 84) u100 100)⟩,⟨Z917,Z4496,Z917,Z917⟩,⟨Z2007,(R (R (R Z5408 u22 22) u86 86) u112 112),Z2007,Z2007⟩,⟨(R u113 Z2731 113),Z6484,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z386,Z3649,(R Z7203 u88 88),Z386⟩,⟨Z1192,(R (R Z4797 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2143,(R Z5832 u112 112),Z2143,Z2143⟩,⟨Z2902,Z6696,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z555 79),Z3861,(R Z7498 u88 88),(R u79 Z555 79)⟩,⟨(R Z1418 u26 26),(R (R Z5075 u22 22) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2350,Z6056,Z2350,Z2350⟩,⟨(R u127 Z3062 127),Z6792,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u63 Z3237 63),(R Z6951 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z730 15),(R Z4228 u84 84),Z7716,(R u15 Z730 15)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z5312 u84 84),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u113 Z2571 113),Z6316,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3465,Z7104,(R u65 Z239 65)⟩,⟨Z973,Z4644,Z973,Z973⟩,⟨(R u36 Z2035 36),Z5595,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2778 u22 22),Z6532,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3701,Z7245,(R u1 Z424 1)⟩,⟨(R u90 Z1316 90),(R (R Z4905 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2178 108),Z5868,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2946 113),Z6720,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z600 108),Z3922,(R Z7538 u88 88),(R u108 Z600 108)⟩,⟨Z1465,(R Z5159 u102 102),Z1465,Z1465⟩,⟨Z2366,Z6099,Z2366,Z2366⟩,⟨Z3108,Z6812,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R Z3263 u95 95) 127),Z7007,(R u1 Z91 1)⟩,⟨(R u79 Z751 79),(R (R Z4268 u22 22) u86 86),Z7801,(R u79 Z751 79)⟩,⟨Z1912,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2624 113),(R Z6375 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3524,Z7141,(R (R Z299 u86 86) u102 102)⟩,⟨Z989,(R Z4710 u112 112),Z989,Z989⟩,⟨Z2066,Z5706,Z2066,Z2066⟩,⟨(R u63 Z2824 63),Z6604,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z481,Z3759,(R Z7316 u88 88),Z481⟩,⟨(R u90 Z1332 90),(R (R Z4946 u22 22) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2271 108),Z5983,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2990 u26 26),Z6741,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z632 15),Z4038,(R Z7563 u88 88),(R u15 Z632 15)⟩,⟨(R Z1499 u95 95),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2401,Z6140,Z2401,Z2401⟩,⟨(R u127 Z3151 127),Z6835,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3319,Z7036,(R u36 Z148 36)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4308 u22 22) u86 86),Z7850,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u34 Z1937 34),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u36 Z2667 36),Z6424,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3591,Z7168,(R u79 Z346 79)⟩,⟨Z1130,(R Z4777 u84 84),Z1130,Z1130⟩,⟨(R Z2109 u33 33),(R (R Z5807 u102 102) u112 112),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2872,Z6644,Z2872,Z2872⟩⟩,⟨⟨(R u90 Z505 90),Z3817,Z7392,(R u90 Z505 90)⟩,⟨Z1369,Z5041,Z1369,Z1369⟩,⟨Z2321,Z6023,Z2321,Z2321⟩,⟨Z3018,Z6763,Z3018,Z3018⟩⟩,⟨⟨Z678,Z4098,Z7611,Z678⟩,⟨(R u96 Z1644 96),(R Z5235 u84 84),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,Z6872,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3221,Z6906,(R u65 Z26 65)⟩,⟨Z715,Z4184,Z7682,Z715⟩,⟨Z1808,(R Z5293 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2542 49),Z6268,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3418,(R Z7087 u88 88),(R u1 Z200 1)⟩,⟨Z940,(R (R Z4606 u102 102) u112 112),Z940,Z940⟩,⟨Z2016,(R (R (R Z5412 u22 22) u86 86) u112 112),Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6492,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z397,Z3661,(R Z7208 u88 88),Z397⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4870 u102 102),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u34 Z2153 34),(R Z5839 u112 112),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2909 u88 88),Z6704,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z565,Z3874,(R Z7505 u88 88),Z565⟩,⟨(R u96 Z1426 96),(R (R Z5081 u22 22) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2354,Z6068,Z2354,Z2354⟩,⟨Z3073,(R Z6797 u88 88),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3242 63),(R Z6957 u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z735 15),(R (R Z4240 u84 84) u112 112),Z7731,(R u15 Z735 15)⟩,⟨Z1873,(R (R Z5319 u22 22) u86 86),Z1873,Z1873⟩,⟨(R Z2593 u98 98),Z6339,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z262,Z3491,Z7114,Z262⟩,⟨Z977,Z4673,Z977,Z977⟩,⟨Z2039,Z5632,Z2039,Z2039⟩,⟨(R Z2800 u102 102),Z6576,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,Z7269,(R u65 Z440 65)⟩,⟨(R u90 Z1320 90),(R Z4917 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2203,Z5942,Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z6725,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3982 u84 84),(R Z7544 u88 88),(R u108 Z606 108)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨Z2370,Z6107,Z2370,Z2370⟩,⟨(R u108 Z3113 108),Z6817,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3267 63),Z7013,(R u65 Z115 65)⟩,⟨Z758,(R (R Z4282 u22 22) u86 86),Z7813,Z758⟩,⟨(R Z1922 u102 102),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6388 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3547,Z7148,(R u15 Z315 15)⟩,⟨Z1023,(R Z4720 u112 112),Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5792 u102 102) u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z2840 127),Z6616,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3763,Z7334,(R Z485 u26 26)⟩,⟨(R u90 Z1336 90),(R (R Z4951 u22 22) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z5995,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u90 Z2995 90),Z6746,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4052,Z7574,(R u79 Z646 79)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3162 127),Z6849,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3325,Z7052,(R u36 Z157 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4324,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1943 34),(R (R Z5395 u22 22) u86 86),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2694 u100 100),Z6444,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z359,Z3598,Z7172,Z359⟩,⟨Z1153,(R Z4782 u84 84),Z1153,Z1153⟩,⟨Z2116,(R (R Z5811 u102 102) u112 112),Z2116,Z2116⟩,⟨Z2878,Z6652,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z517 15),Z3829,Z7422,(R u15 Z517 15)⟩,⟨Z1381,(R Z5047 u112 112),Z1381,Z1381⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨(R u63 Z3025 63),Z6772,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,Z4112,Z7622,Z690⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5243 u84 84) u112 112),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2526 113),Z6204,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3198,Z6880,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3209,(R Z6887 u88 88),(R u1 Z8 1)⟩,⟨Z695,(R (R Z4126 u22 22) u86 86),Z7631,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6219,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z162,Z3375,Z7069,Z162⟩,⟨Z864,Z4448,Z864,Z864⟩,⟨Z1983,(R (R Z5400 u22 22) u86 86),Z1983,Z1983⟩,⟨(R (R Z2699 u84 84) u100 100),Z6464,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z375,Z3635,Z7181,Z375⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z4790 u22 22) u86 86) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2131,(R Z5816 u102 102),Z2131,Z2131⟩,⟨Z2885,Z6667,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z531 15),Z3845,Z7459,(R u15 Z531 15)⟩,⟨(R Z1392 u95 95),(R (R Z5064 u84 84) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u127 Z3045 127),Z6781,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3226,Z6929,(R u65 Z31 65)⟩,⟨Z720,(R Z4194 u84 84),Z7703,Z720⟩,⟨(R Z1815 u100 100),(R (R Z5303 u84 84) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6284,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3451,(R Z7093 u88 88),(R u65 Z225 65)⟩,⟨(R Z964 u84 84),(R Z4620 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2027,(R (R Z5417 u22 22) u86 86),Z2027,Z2027⟩,⟨Z2756,Z6512,Z2756,Z2756⟩⟩,⟨⟨(R Z404 u88 88),Z3670,Z7225,(R Z404 u88 88)⟩,⟨(R u90 Z1262 90),Z4877,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2165 108),Z5856,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2921 49),Z6713,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3882,(R Z7519 u88 88),(R Z588 u44 44)⟩,⟨(R u90 Z1436 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2359,Z6080,Z2359,Z2359⟩,⟨(R Z3096 u44 44),(R Z6803 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3251 127),Z6978,(R u65 Z64 65)⟩,⟨(R u79 Z742 79),(R Z4252 u84 84),Z7791,(R u79 Z742 79)⟩,⟨Z1885,(R (R Z5325 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u49 Z2606 49),Z6348,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z275,Z3500,Z7122,Z275⟩,⟨Z982,Z4688,Z982,Z982⟩,⟨Z2044,(R Z5677 u102 102),Z2044,Z2044⟩,⟨(R (R Z2805 u86 86) u102 102),Z6591,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3737,Z7292,(R u65 Z450 65)⟩,⟨(R u90 Z1325 90),(R Z4934 u84 84),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u108 Z2218 108),Z5963,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2966,Z6732,Z2966,Z2966⟩⟩,⟨⟨(R u108 Z611 108),Z4000,(R Z7551 u88 88),(R u108 Z611 108)⟩,⟨Z1482,(R Z5179 u112 112),Z1482,Z1482⟩,⟨Z2393,Z6120,Z2393,Z2393⟩,⟨Z3119,Z6826,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3292 127),Z7020,(R u65 Z127 65)⟩,⟨(R u15 Z765 15),(R (R Z4296 u22 22) u86 86),Z7827,(R u15 Z765 15)⟩,⟨(R u34 Z1930 34),(R (R Z5362 u22 22) u86 86),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2654,(R Z6399 u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z331 79),Z3561,Z7155,(R u79 Z331 79)⟩,⟨Z1064,(R Z4747 u112 112),Z1064,Z1064⟩,⟨Z2086,(R Z5799 u102 102),Z2086,Z2086⟩,⟨(R u127 Z2850 127),Z6627,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z496,Z3773,Z7346,Z496⟩,⟨Z1341,(R (R Z5025 u102 102) u112 112),Z1341,Z1341⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6004,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u90 Z3004 90),Z6752,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4060 u22 22) u86 86),Z7586,(R u79 Z658 79)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R Z2476 u44 44),Z6160,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3175,Z6860,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3213,Z6897,(R u65 Z19 65)⟩,⟨Z706,Z4144,Z7657,Z706⟩,⟨(R u36 (R u34 Z1727 34) 36),(R (R Z5280 u84 84) u102 102),(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,⟨(R u113 Z2535 113),Z6227,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3392,Z7076,(R Z189 u100 100)⟩,⟨(R (R Z889 u22 22) u26 26),Z4468,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2002,(R (R Z5405 u22 22) u86 86),Z2002,Z2002⟩,⟨(R u49 Z2707 49),Z6480,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z379,Z3642,Z7187,Z379⟩,⟨(R Z1181 u95 95),(R (R Z4794 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2136,(R Z5824 u112 112),Z2136,Z2136⟩,⟨Z2896,Z6691,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z545 79),Z3854,Z7487,(R u79 Z545 79)⟩,⟨Z1403,(R Z5071 u84 84),Z1403,Z1403⟩,⟨Z2347,Z6051,Z2347,Z2347⟩,⟨(R u127 Z3056 127),Z6786,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3233 63),(R Z6947 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z726 15),(R Z4208 u84 84),Z7709,(R u15 Z726 15)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R (R Z5309 u84 84) u112 112),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6292,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,Z7100,(R u65 Z233 65)⟩,⟨Z969,(R Z4636 u112 112),Z969,Z969⟩,⟨(R u36 Z2031 36),Z5492,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2775 u22 22),Z6523,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3684,Z7235,(R u1 Z411 1)⟩,⟨(R u90 Z1268 90),(R Z4890 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2172,(R Z5864 u112 112),Z2172,Z2172⟩,⟨(R u49 Z2932 49),(R Z6717 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z593,Z3902,(R Z7532 u88 88),Z593⟩,⟨Z1453,Z5124,Z1453,Z1453⟩,⟨Z2363,Z6092,Z2363,Z2363⟩,⟨(R u108 Z3105 108),Z6809,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u127 Z3257 127),Z6990,(R Z87 u98 98)⟩,⟨(R u79 Z747 79),(R (R Z4262 u22 22) u86 86),Z7796,(R u79 Z747 79)⟩,⟨(R Z1896 u33 33),(R (R Z5344 u22 22) u86 86),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2621 113),(R Z6368 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3510,Z7137,(R (R Z296 u86 86) u102 102)⟩,⟨Z986,Z4700,Z986,Z986⟩,⟨(R u36 Z2048 36),(R Z5698 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2814 63),Z6599,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z460,Z3746,(R Z7308 u88 88),Z460⟩,⟨(R u90 Z1329 90),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2229,(R Z5975 u88 88),Z2229,Z2229⟩,⟨(R Z2987 u26 26),Z6737,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),Z4032,(R Z7556 u88 88),(R u15 Z620 15)⟩,⟨(R Z1495 u95 95),(R Z5189 u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6135,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3127 63),Z6831,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z139,(R u127 (R u96 Z3299 96) 127),Z7032,Z139⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4302 u22 22) u86 86),Z7839,(R u96 (R u79 Z787 79) 96)⟩,⟨Z1934,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1934,Z1934⟩,⟨(R u36 Z2664 36),Z6419,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3579,Z7160,(R u79 Z341 79)⟩,⟨(R Z1074 u86 86),(R Z4772 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u33 33),(R (R Z5803 u102 102) u112 112),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2863,Z6639,Z2863,Z2863⟩⟩,⟨⟨(R u90 Z501 90),Z3813,Z7369,(R u90 Z501 90)⟩,⟨Z1363,(R Z5032 u112 112),Z1363,Z1363⟩,⟨Z2313,Z6016,Z2313,Z2313⟩,⟨(R u90 Z3010 90),Z6760,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z671,(R Z4086 u102 102),Z7603,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5215 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3186,Z6866,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3218,Z6901,(R u65 Z23 65)⟩,⟨Z712,Z4172,Z7665,Z712⟩,⟨(R u36 Z1773 36),(R (R Z5288 u84 84) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2539 113),Z6263,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3412,(R Z7082 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z922,Z4508,Z922,Z922⟩,⟨Z2009,(R (R Z5409 u22 22) u86 86),Z2009,Z2009⟩,⟨(R u113 Z2732 113),Z6487,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z390,Z3651,(R Z7204 u88 88),Z390⟩,⟨Z1201,(R (R Z4798 u22 22) u86 86),Z1201,Z1201⟩,⟨(R u34 Z2144 34),(R Z5833 u112 112),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2906,Z6699,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z556 79),Z3863,(R Z7499 u88 88),(R u79 Z556 79)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5076 u22 22) u86 86),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2351,Z6059,Z2351,Z2351⟩,⟨(R u127 Z3063 127),(R Z6793 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3238 63),(R Z6952 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z731 15),(R Z4232 u84 84),Z7719,(R u15 Z731 15)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R (R Z5314 u22 22) u86 86),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u113 Z2572 113),Z6323,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z247,Z3467,Z7106,Z247⟩,⟨Z974,Z4648,Z974,Z974⟩,⟨(R u36 Z2036 36),(R Z5618 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2779 u22 22),Z6571,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3703,Z7246,(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),Z4909,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2181,(R Z5870 u112 112),Z2181,Z2181⟩,⟨(R u113 Z2947 113),Z6722,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z601 108),Z3974,(R Z7539 u88 88),(R u108 Z601 108)⟩,⟨Z1466,(R Z5160 u102 102),Z1466,Z1466⟩,⟨Z2367,Z6100,Z2367,Z2367⟩,⟨(R u108 Z3109 108),Z6814,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3264,Z7008,(R u1 Z92 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4277 u22 22) u86 86) u102 102),Z7802,(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),(R (R Z5349 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6379 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3525,Z7142,Z300⟩,⟨Z990,(R Z4712 u112 112),Z990,Z990⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5707,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z2826 63),Z6607,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3760,(R Z7317 u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1333 90),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2272 108),Z5984,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z2991 u26 26),Z6742,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z633 15),Z4040,(R Z7564 u88 88),(R u15 Z633 15)⟩,⟨Z1500,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6143,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3152 127),Z6836,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3320,Z7037,(R u36 Z150 36)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4310 u22 22) u86 86),Z7852,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1940,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1940,Z1940⟩,⟨Z2669,Z6428,Z2669,Z2669⟩⟩,⟨⟨Z349,Z3593,Z7169,Z349⟩,⟨Z1132,(R Z4779 u84 84),Z1132,Z1132⟩,⟨Z2110,(R Z5808 u102 102),Z2110,Z2110⟩,⟨Z2874,Z6647,Z2874,Z2874⟩⟩,⟨⟨Z507,Z3823,Z7395,Z507⟩,⟨Z1371,Z5042,Z1371,Z1371⟩,⟨Z2326,Z6024,Z2326,Z2326⟩,⟨(R u63 Z3019 63),(R Z6765 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z683,Z4100,Z7615,Z683⟩,⟨(R u96 Z1645 96),(R (R Z5238 u84 84) u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2518 49),Z6199,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3195,Z6873,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3222,Z6914,(R u65 Z27 65)⟩,⟨Z716,Z4188,Z7683,Z716⟩,⟨Z1809,(R (R Z5294 u84 84) u112 112),Z1809,Z1809⟩,⟨(R u49 Z2543 49),Z6271,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3420,(R Z7088 u88 88),(R u1 Z201 1)⟩,⟨Z941,(R (R Z4608 u102 102) u112 112),Z941,Z941⟩,⟨Z2019,(R (R (R Z5413 u22 22) u86 86) u112 112),Z2019,Z2019⟩,⟨(R u113 Z2744 113),Z6499,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3663,(R Z7211 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4871 u102 102),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u34 Z2154 34),(R Z5843 u112 112),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2910 u88 88),Z6707,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z567,Z3875,(R Z7508 u88 88),Z567⟩,⟨(R u96 Z1427 96),(R (R Z5082 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2355,Z6071,Z2355,Z2355⟩,⟨Z3086,(R Z6798 u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u63 Z3247 63),(R Z6958 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z736 15),(R Z4242 u84 84),Z7769,(R u15 Z736 15)⟩,⟨Z1874,(R (R Z5320 u22 22) u86 86),Z1874,Z1874⟩,⟨Z2594,Z6340,Z2594,Z2594⟩⟩,⟨⟨(R Z268 u22 22),Z3493,Z7115,(R Z268 u22 22)⟩,⟨Z978,Z4676,Z978,Z978⟩,⟨Z2040,(R Z5639 u112 112),Z2040,Z2040⟩,⟨(R Z2801 u86 86),Z6579,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,Z7275,(R u65 Z441 65)⟩,⟨(R u90 Z1321 90),Z4920,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2204,Z5955,Z2204,Z2204⟩,⟨(R u113 Z2956 113),Z6727,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z607 108),(R Z3984 u84 84),(R Z7546 u88 88),(R u108 Z607 108)⟩,⟨Z1473,Z5173,Z1473,Z1473⟩,⟨Z2373,Z6108,Z2373,Z2373⟩,⟨(R u108 Z3114 108),Z6820,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3269 63),Z7014,(R u65 Z116 65)⟩,⟨(R u15 Z759 15),(R (R Z4284 u22 22) u86 86),Z7815,(R u15 Z759 15)⟩,⟨Z1923,(R (R Z5355 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2636 113),(R Z6391 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3553,Z7149,(R u15 Z317 15)⟩,⟨Z1037,Z4724,Z1037,Z1037⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5795 u102 102),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z2841 127),Z6619,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z486,Z3764,Z7336,Z486⟩,⟨(R u90 Z1337 90),Z4960,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z5996,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z2997,Z6747,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z647 79),(R Z4054 u84 84),Z7575,(R u79 Z647 79)⟩,⟨(R u96 Z1529 96),(R (R (R Z5201 u22 22) u84 84) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6153,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z6852,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z158,Z3326,(R Z7054 u88 88),Z158⟩,⟨(R u113 (R u65 Z847 65) 113),Z4364,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1944,(R (R Z5396 u22 22) u86 86),Z1944,Z1944⟩,⟨(R Z2695 u84 84),Z6448,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z365,Z3613,(R Z7174 u88 88),Z365⟩,⟨Z1154,(R Z4783 u84 84),Z1154,Z1154⟩,⟨Z2121,(R (R Z5812 u102 102) u112 112),Z2121,Z2121⟩,⟨Z2880,Z6659,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z518 15),Z3830,Z7431,(R u15 Z518 15)⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨Z2330,Z6032,Z2330,Z2330⟩,⟨(R u63 Z3030 63),Z6775,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z691,Z4116,Z7627,Z691⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z5244 u84 84),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2527 113),Z6207,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3200,Z6881,Z3200,Z3200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37990 ok37990)
