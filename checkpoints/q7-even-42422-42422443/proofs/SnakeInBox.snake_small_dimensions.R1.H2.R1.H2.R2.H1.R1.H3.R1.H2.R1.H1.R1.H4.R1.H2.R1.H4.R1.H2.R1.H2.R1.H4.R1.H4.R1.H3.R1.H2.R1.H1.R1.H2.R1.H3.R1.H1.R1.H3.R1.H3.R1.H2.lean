import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657969217) (lf 1004413778987139114) (lf 57349)) (node (lf 6509830173) (lf 102265520652346) (lf 9002902902068126203924) (lf 6509830173)) (node (lf 12175256455500821782538) (lf 783712101364776988) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 860261) (lf 1080977167783411776) (lf 860261) (lf 860261))) (node (node (lf 92369178460292) (lf 3547567) (lf 909832140706365500) (lf 92369178460292)) (node (lf 90068884478223274941366282) (lf 1117009268907638868) (lf 7453331373773036159014) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 8855256902879259574312) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846250187) (lf 1117012562409111628) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3211625) (lf 1044950569250971730) (lf 5570207763)) (node (lf 11215908652483279650832) (lf 9664200720) (lf 7748524327043827548220) (lf 11215908652483279650832)) (node (lf 5839052823) (lf 14227767340) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 1004411577950584844) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698127515) (lf 927848735823216664) (lf 891789696731381772) (lf 14698127515)) (node (lf 103916399648939) (lf 8043600154838469885976) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 8855392014166615818286) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615707) (lf 1004400584444756004) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 3391763) (lf 1099000916034355242) (lf 1335431)) (node (lf 417827) (lf 113260637044800) (lf 765702100364902436) (lf 417827)) (node (lf 7315497035) (lf 1080949679992602652) (lf 7315497035) (lf 7315497035)) (node (lf 7986815079) (lf 14362001484) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 1004413780866187334) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1135030264486920288) (lf 8707709972986590625834) (lf 24741897609229)) (node (lf 12470512453668838203410) (lf 131952670539816) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104396091621) (lf 8265105231896812109908) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980732527781374738436) (lf 3309941) (lf 1098999263142862940) (lf 83418980732527781374738436)) (node (lf 16443220147) (lf 131951059927056) (lf 8707809069770579001418) (lf 16443220147)) (node (lf 8120967253) (lf 1008919572671741996) (lf 8120967253) (lf 8120967253)) (node (lf 13724936101522781798484) (lf 1062972117002059788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663781805736280084) (lf 89620667170844) (lf 8707754992490189996044) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 116558433779736) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008927827197329564) (lf 954863182198341686) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727732084797) (lf 1004418176631062564) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1220741) (lf 3178789) (lf 1062954527366152242) (lf 1220741)) (node (lf 30239724216359) (lf 14362894422) (lf 990882084149461028) (lf 30239724216359)) (node (lf 61028331806795) (lf 1008892084881031196) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282196226605860044900) (lf 136353669906516) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 85771571798154) (lf 3277139) (lf 936859779543466058) (lf 85771571798154)) (node (lf 3154468903) (lf 756683905188560912) (lf 9002947954557074407474) (lf 3154468903)) (node (lf 6241820755) (lf 954858784151683116) (lf 6241820755) (lf 6241820755)) (node (lf 16040943791) (lf 9298276029010826690656) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 3506559) (lf 7453151215494289850380) (lf 10537312389)) (node (lf 31339772796951) (lf 7822122132363240767512) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 1117024657037197356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549845) (lf 122605479067668) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730837) (lf 102265520603180) (lf 6567779561946705330196) (lf 121508719730837)) (node (lf 1564859) (lf 9150512885654113337368) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 8855446061760190873654) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527069) (lf 1004400584578973734) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 115461539381304) (lf 13355835527)) (node (lf 31338833174565) (lf 117660831105100) (lf 8117477209723059650596) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 92363272060968) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117020816129425576) (lf 954876376337989708) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 3277149) (lf 945870283775557712) (lf 11745222791)) (node (lf 4362461225) (lf 1080943082922672144) (lf 1044946171204288568) (lf 4362461225)) (node (lf 6241820693) (lf 954865381221548076) (lf 6241820693) (lf 6241820693)) (node (lf 132507057856721) (lf 860278797688422412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026202252887867526) (lf 1080953530431176720) (lf 6272640659568023879692) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 83567984345112) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 981880382318706734) (lf 53332555817037) (lf 53332555817037)) (node (lf 9150697582724241866934) (lf 990873288258060308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319055) (lf 136350381572140) (lf 846758097833099284) (lf 1319055)) (node (lf 1468220762757849094) (lf 9150666008041444212760) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1990885) (lf 13825065024) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 1044940128051331110) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 945849386612178986) (lf 90119)) (node (lf 4362346513) (lf 927843788759089210) (lf 9002947938064399990804) (lf 4362346513)) (node (lf 129207314800843) (lf 8264925057125391384604) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693605) (lf 1008923970718318656) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3260741) (lf 945860937725395004) (lf 5033271307)) (node (lf 129204361715851) (lf 1008923977362178134) (lf 9002956955159259398182) (lf 129204361715851)) (node (lf 131956429430990) (lf 92364077531176) (lf 131956429430990) (lf 131956429430990)) (node (lf 1941613) (lf 1135030259721961548) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3342697) (lf 1062972121699680338) (lf 10134659219)) (node (lf 1466419) (lf 963849490866372624) (lf 8707773033276978577468) (lf 1466419)) (node (lf 135804116066455) (lf 16107044908) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315699) (lf 936825694683004940) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111115) (lf 981891931351760920) (lf 1044912086343680012) (lf 14698111115)) (node (lf 102816351084699) (lf 9297978751853001097240) (lf 102816351084699) (lf 102816351084699)) (node (lf 105180088500219139439820828) (lf 8265123225404600696878) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599027) (lf 846766896274964516) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597579) (lf 3326229) (lf 891817741525762098) (lf 1597579)) (node (lf 1466531) (lf 123158389325888) (lf 8560054952304818077732) (lf 1466531)) (node (lf 59928551710733) (lf 113260167282716) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 16643981388) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3408207) (lf 945864779774967878) (lf 42334217707533)) (node (lf 59926403964941) (lf 684626311150501904) (lf 8707800044979138199594) (lf 59926403964941)) (node (lf 118211795902611) (lf 1116985074618302504) (lf 118211795902611) (lf 118211795902611)) (node (lf 138554573168874) (lf 8855446078252865290324) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10182981046451145187332) (lf 3187075) (lf 1062977062656868447) (lf 10182981046451145187332)) (node (lf 12684927125) (lf 1080943082922934288) (lf 8707854109065387671632) (lf 12684927125)) (node (lf 1549304248956272724) (lf 963886874261880876) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712114419) (lf 860277698713649172) (lf 16712114419) (lf 16712114419))) (node (node (lf 86322065875085) (lf 954870333855924252) (lf 8707773006888699510796) (lf 86322065875085)) (node (lf 68723839311901) (lf 136349643374616) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 1135007169977516086) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329235005) (lf 1044940127917113380) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 1099000916571226162) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 15033983072) (lf 7305757420083579682852) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 8855364982673246896156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860044840) (lf 131955757547606) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1140973575) (lf 3211609) (lf 1004418179181199434) (lf 1140973575)) (node (lf 131403384971431) (lf 756683907336044560) (lf 9003074055346641010738) (lf 131403384971431)) (node (lf 6241820755) (lf 1116988373152940076) (lf 6241820755) (lf 6241820755)) (node (lf 8855513644349823500462) (lf 105014501302310) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 89619861700624) (lf 6125057699778824273932) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 756688303235072024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 819750794793762862) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147479) (lf 891817739512496148) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939732) (lf 1597484) (lf 7748371182666264117268) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 8265096191712208519192) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714698912) (lf 102259682181178) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703836) (lf 1004411579695415334) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10268844167) (lf 3424567) (lf 127556167467064) (lf 10268844167)) (node (lf 57728185999399) (lf 136352529055820) (lf 8707800041680603316260) (lf 57728185999399)) (node (lf 62127843434573) (lf 1008898681950535720) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742795) (lf 1135020364117164108) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3440993) (lf 1004423677142073424) (lf 1187857)) (node (lf 7583834159) (lf 783705504295010320) (lf 990906273405468728) (lf 7583834159)) (node (lf 121510330785941) (lf 1116994970222805036) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507124957392) (lf 765688908842614796) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2214797333) (lf 756694357796782104) (lf 6567806579146423091212) (lf 2214797333)) (node (lf 35737953443865) (lf 1080947480969183256) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605909) (lf 11677564974) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131113) (lf 1044957719029415956) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269903) (lf 13087653934) (lf 990873288056438804) (lf 1269903)) (node (lf 127008023109831) (lf 8855193845887406506012) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 15033172032) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 1098983323579875366) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 9518673074317735018500) (lf 3326211) (lf 1044940128319766570) (lf 9518673074317735018500)) (node (lf 10805813393) (lf 1008908582051905594) (lf 8707854076080038838292) (lf 10805813393)) (node (lf 981897982089117834) (lf 7822239228152575868956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906709733) (lf 1080987063388209216) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3211591) (lf 1004423675799896124) (lf 10403029131)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 846770192461004842) (lf 1053937981793255562)) (node (lf 131956429430928) (lf 1080956277062369320) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727060930605) (lf 7896161339924160348238) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3342701) (lf 1099000918718709842) (lf 12013723795)) (node (lf 12282388627) (lf 1116971880478670864) (lf 9002956967253887303740) (lf 12282388627)) (node (lf 1108007568553853078) (lf 119852807847980) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867123) (lf 990896930777956364) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944730714125) (lf 1116982327987077144) (lf 7453331359479384997900) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 10201071640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 9150666020136072118318) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 1004411579561197604) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1004413779524010034) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 136352529055808) (lf 7305712384087305895972) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 123155772080156) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 123159127523406) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 1044943972181205062) (lf 81000834017446539126980612)) (node (lf 4094009357) (lf 83572547584016) (lf 945853783786061874) (lf 4094009357)) (node (lf 133605092909203) (lf 9150593959243499175976) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 8855446079352376918102) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312403) (lf 3416479) (lf 1099005867393450088) (lf 10537312403)) (node (lf 103366039732372) (lf 8265105194513416765456) (lf 9003074085033454960744) (lf 103366039732372)) (node (lf 1549304248956272664) (lf 1117009263874179116) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139104933028069) (lf 747678908379611156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 8707809035685718540300) (lf 121508719730843)) (node (lf 139100906021021) (lf 981868287690899480) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 123157516910646) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 1062939679261450276) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 108858027065400) (lf 4764917767)) (node (lf 127005875314855) (lf 16644595832) (lf 8117414159328276348964) (lf 127005875314855)) (node (lf 131405666967751) (lf 8265123215508996046876) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835915945) (lf 131956025983066) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301723143) (lf 3359067) (lf 1044946177043005514) (lf 5301723143)) (node (lf 1071961176664260774) (lf 819734300642869264) (lf 990895278289027128) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 100060658843692) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695761) (lf 127556167467103) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 89619861864464) (lf 6936714439023520940044) (lf 10268893319)) (node (lf 135801968320663) (lf 7895963151853741735960) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 9150404811357684154414) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 909808494965243924) (lf 16712130791) (lf 16712130791))) (node (node (lf 270363) (lf 116559171977260) (lf 6936723450620822208532) (lf 270363)) (node (lf 178127595274316) (lf 8265105198911463276568) (lf 178127595274316) (lf 178127595274316)) (node (lf 942181) (lf 117660227125306) (lf 942181) (lf 942181)) (node (lf 1139544861982818492) (lf 936839988334166054) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11342585989) (lf 3506491) (lf 129749620613176) (lf 11342585989)) (node (lf 7046897705) (lf 963883580894396494) (lf 9003056033251550101540) (lf 7046897705)) (node (lf 62128917192781) (lf 783718698434543656) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255266859) (lf 1117009263874179148) (lf 8255266859) (lf 8255266859))) (node (node (lf 14026940559) (lf 3539297) (lf 1062963868517261392) (lf 14026940559)) (node (lf 7583670313) (lf 8855220860888101011472) (lf 1098993765584617528) (lf 7583670313)) (node (lf 120960574963860) (lf 116553870213164) (lf 120960574963860) (lf 120960574963860)) (node (lf 7852679251) (lf 1004400582834143244) (lf 7852679251) (lf 7852679251))) (node (node (lf 87971199107220) (lf 878304192119652376) (lf 8117333081340843999244) (lf 87971199107220)) (node (lf 11511308769138242404392) (lf 783709902341521432) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605853) (lf 131953073193006) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121032761) (lf 1098983322371915796) (lf 8121032761) (lf 8121032761))) (node (node (lf 1564823) (lf 1116988376039227438) (lf 7305757411287486660628) (lf 1564823)) (node (lf 1035945575395639430) (lf 85766202294300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 113254932774976) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 1004400584847409194) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1062942977796333610) (lf 1335429)) (node (lf 15100813457) (lf 1135014320964337722) (lf 747687701855387684) (lf 15100813457)) (node (lf 5436448843) (lf 9297996768450533867548) (lf 5436448843) (lf 5436448843)) (node (lf 15906676901) (lf 1135039055815114816) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3342663) (lf 1062952873400983612) (lf 13624270987)) (node (lf 4094009387) (lf 1080987066810892384) (lf 7453331375972059414570) (lf 4094009387)) (node (lf 50033618214931) (lf 113260972589096) (lf 50033618214931) (lf 50033618214931)) (node (lf 110016824881924623630630956) (lf 9298122896727891165262) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 3178869) (lf 1062970471157170268) (lf 14161436819)) (node (lf 133603213598867) (lf 116557896908816) (lf 9003074060844199149628) (lf 133603213598867)) (node (lf 5839167513) (lf 138546787221548) (lf 5839167513) (lf 5839167513)) (node (lf 112434676557187077582389332) (lf 1044912086343999500) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51129237020685) (lf 783715955829489692) (lf 8707709956493916209164) (lf 51129237020685)) (node (lf 35738222026797) (lf 1116976278525181976) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 7822257256844736544822) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 936853736860024868) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 990896933328093234) (lf 2483200005)) (node (lf 15369314469) (lf 13826023502) (lf 846766893926121508) (lf 15369314469)) (node (lf 59929625468941) (lf 927827290380402716) (lf 59929625468941) (lf 59929625468941)) (node (lf 15503777959) (lf 117661971955796) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3342673) (lf 1062972120894373958) (lf 86321394720901)) (node (lf 59927477723173) (lf 702640711002193936) (lf 9002857882564526833714) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 837765192095219756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194343) (lf 9298239996915272777818) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525703317) (lf 3383707) (lf 6051198665889813790732) (lf 117108525703317)) (node (lf 1098981675118133396) (lf 9298239956233342550032) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 50033349713947) (lf 1080983764853276716) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114405) (lf 860285395295158292) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638221) (lf 92369916002344) (lf 9003001976861882023948) (lf 103914654638221)) (node (lf 532543) (lf 1134990677303197720) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1116992771199696950) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 1099000915631702052) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1237127) (lf 3211569) (lf 122609103093816) (lf 1237127)) (node (lf 8486322021408760414342) (lf 116553870311459) (lf 7453376408669798318116) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 9298239962830412316700) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905372803241) (lf 136354475212896) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239183) (lf 3490139) (lf 1062960569982378058) (lf 11745239183)) (node (lf 3154485289) (lf 954842291477250064) (lf 936857579513495608) (lf 3154485289)) (node (lf 958549) (lf 1135007169977434156) (lf 958549) (lf 958549)) (node (lf 111225898279995991999184976) (lf 1004384090159480844) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642899) (lf 954852740864573456) (lf 7748371178268217606156) (lf 14429642899)) (node (lf 1107989974220062870) (lf 783709901133545496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029609626) (lf 11677466670) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880247) (lf 945860935041040404) (lf 16577880247) (lf 16577880247))) (node (node (lf 778267) (lf 123156241842220) (lf 9002776801278559600660) (lf 778267)) (node (lf 1459221260487196676) (lf 9298140881439586730008) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 876579) (lf 9150566947541339553850) (lf 876579) (lf 876579)) (node (lf 1007711) (lf 1004418176765280294) (lf 1007711) (lf 1007711)))) (node (node (node (lf 83572548485252) (lf 3408193) (lf 134155384815672) (lf 83572548485252)) (node (lf 15637749925) (lf 1135020366734786638) (lf 846767993437749286) (lf 15637749925)) (node (lf 12396716473473078771788) (lf 8264925063722461151272) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 15906726091) (lf 1117010363385823308) (lf 15906726091) (lf 15906726091))) (node (node (lf 14027071633) (lf 3260771) (lf 990907379560972370) (lf 14027071633)) (node (lf 4362412049) (lf 8855256889685120040976) (lf 1062977062656868408) (lf 4362412049)) (node (lf 1761367) (lf 136347495432236) (lf 1761367) (lf 1761367)) (node (lf 7718199347) (lf 860290892316508172) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107389979) (lf 13087473688) (lf 801717703244398604) (lf 6107389979)) (node (lf 32439015923739) (lf 9150368770466037219352) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 1080959575597350958) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712122612) (lf 1004393987374891044) (lf 16712122612) (lf 16712122612))) (node (node (lf 8191210140627507527822) (lf 107214598144054) (lf 8117414150532183326740) (lf 8191210140627507527822)) (node (lf 58829174317131) (lf 1080949679992438812) (lf 58829174317131) (lf 58829174317131)) (node (lf 8929278100447367282850) (lf 136347495530560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 1004406082405629994) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90117) (lf 8657838145) (lf 936853737262678058) (lf 90117)) (node (lf 2214797329) (lf 12483584058) (lf 7748542319452104507412) (lf 2214797329)) (node (lf 12175328513094859710474) (lf 783712102170083356) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7047258149) (lf 1008922871206674496) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3178821) (lf 909830485197799484) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 8560136018197622521894) (lf 90068884532266470469812234)) (node (lf 123709085573265) (lf 9150404808059149271080) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846250155) (lf 1135026961187029068) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570256915) (lf 3228009) (lf 1044957723190165586) (lf 5570256915)) (node (lf 11216124835161132335144) (lf 79169937997840) (lf 8707755018878469062716) (lf 11216124835161132335144)) (node (lf 135804116164807) (lf 14362001452) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 909832137485139980) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627475) (lf 954870333587488792) (lf 909804095509299212) (lf 12550627475)) (node (lf 138001394393267) (lf 8264961083723387158552) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 9298113871936450363438) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 105014366765092) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 3178773) (lf 105015306289202) (lf 1597575)) (node (lf 1351843) (lf 116559171977280) (lf 6936741473815424745508) (lf 1351843)) (node (lf 5167996941) (lf 1116978477548437532) (lf 5167996941) (lf 5167996941)) (node (lf 7047274567) (lf 14630469708) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3342667) (lf 936857580520210502) (lf 1155085)) (node (lf 59926403964965) (lf 1117024659922944112) (lf 9002857878166480322602) (lf 59926403964965)) (node (lf 12470512453668972421138) (lf 136350717116456) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1135039063399416036) (lf 9150548947436481200212) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10182981046451145187346) (lf 3342709) (lf 1099000919389798492) (lf 10182981046451145187346)) (node (lf 12013838485) (lf 136349106503696) (lf 9002956974950468698186) (lf 12013838485)) (node (lf 6510256153) (lf 1080977167783411756) (lf 6510256153) (lf 6510256153)) (node (lf 13724936103172250566740) (lf 1098983321835044876) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85837127663781805736280076) (lf 13087506460) (lf 7674755338759085572108) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 117657945423896) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 1008906378532094006) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889558077) (lf 990896932388569124) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1351813) (lf 3195173) (lf 1062947375842844722) (lf 1351813)) (node (lf 30239321546759) (lf 14631067738) (lf 1044925280483213348) (lf 30239321546759)) (node (lf 61028331806791) (lf 1116978477548535836) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751488355205487820840) (lf 138552693194836) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 85771370446980) (lf 3293523) (lf 1004417079669555274) (lf 85771370446980)) (node (lf 3154436111) (lf 6420223621556246741008) (lf 9002956961756329164850) (lf 3154436111)) (node (lf 696403) (lf 981880382318559276) (lf 696403) (lf 696403)) (node (lf 16040911055) (lf 9298276037806919712880) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 3539327) (lf 7748299120674179547148) (lf 14295474325)) (node (lf 65424767508531) (lf 8043483061248158040088) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825607806998102042) (lf 1135039055815114796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443547861) (lf 860290892853379092) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730829) (lf 10939269164) (lf 738671706507608084) (lf 121508719730829)) (node (lf 1564855) (lf 9298086838244058185752) (lf 1564855) (lf 1564855)) (node (lf 123709890896033) (lf 9150593966940080570422) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527037) (lf 105014500982822) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 122609640030264) (lf 11208417415)) (node (lf 57727112241189) (lf 119859854393420) (lf 8707773020082839044132) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 11274649640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117024664621465768) (lf 963883575726948428) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706439) (lf 3318163) (lf 945870277333106768) (lf 13892706439)) (node (lf 3154452497) (lf 1116971880478507024) (lf 1062960569982206008) (lf 3154452497)) (node (lf 64327672045589) (lf 981886979388424236) (lf 64327672045589) (lf 64327672045589)) (node (lf 1085498367919587536) (lf 747674510333100044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 1080971122617221136) (lf 6936723446222775697420) (lf 1253401)) (node (lf 31339772715033) (lf 927825091356885016) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 1008901980485582894) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 1004423673115541524) (lf 2039929) (lf 2039929))) (node (node (lf 1564833) (lf 136352529055788) (lf 891794094777892884) (lf 1564833)) (node (lf 1468229558850871302) (lf 9298275989428408090648) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1876163) (lf 14227767360) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 1044957720237375526) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 1004418177033715754) (lf 155655)) (node (lf 6509830161) (lf 954870335869190202) (lf 8117513229723985657876) (lf 6509830161)) (node (lf 120410416439435) (lf 8855220867485170778140) (lf 120410416439435) (lf 120410416439435)) (node (lf 958565) (lf 1080981565829988416) (lf 958565) (lf 958565))) (node (node (lf 2885804043) (lf 3293509) (lf 1004418178241675324) (lf 2885804043)) (node (lf 129205167022219) (lf 1080981571400237142) (lf 8707908129171172032550) (lf 129205167022219)) (node (lf 123159329751184) (lf 927833887450071080) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129722712141) (lf 1117024657037197388) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403094675) (lf 3178861) (lf 1098993765584617535) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 981863889644290064) (lf 8560226102284798001212) (lf 11289920813158002606098)) (node (lf 1108007568553951430) (lf 16643981356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16309182643) (lf 945860934504169484) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373275) (lf 1008895936929988632) (lf 1062926485121597452) (lf 14698373275)) (node (lf 138001260109995) (lf 837753097870065688) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890978005) (lf 8855419035764380090414) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 1004406082002976804) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1004411580500721714) (lf 1335443)) (node (lf 1351717) (lf 131952334995520) (lf 8707628904894762926116) (lf 1351717)) (node (lf 6241787981) (lf 116558702215196) (lf 6241787981) (lf 6241787981)) (node (lf 16577798375) (lf 116562057658446) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3457359) (lf 1004418178912763974) (lf 42334217805837)) (node (lf 4094009381) (lf 6420151563962208682000) (lf 8707908131370195288106) (lf 4094009381)) (node (lf 133605361361107) (lf 8265105207707556298792) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554371817700) (lf 9150593983432754987092) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321931657363) (lf 3219847) (lf 1062977070374420584) (lf 86321931657363)) (node (lf 16443220133) (lf 7896134284241535614992) (lf 9003002015344788996178) (lf 16443220133)) (node (lf 1549291054145634328) (lf 981901273039798316) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139104664576213) (lf 738671709124853780) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230805) (lf 963877533110681628) (lf 9002920912068589207564) (lf 121506572230805)) (node (lf 68723570745373) (lf 927825091357147160) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 12214435894) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 1044925280483532836) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3326245) (lf 105015977410616) (lf 1105927)) (node (lf 100617059377319) (lf 16107462768) (lf 7453331372673524531236) (lf 100617059377319)) (node (lf 114912858300615) (lf 9150512887853136592924) (lf 114912858300615) (lf 114912858300615)) (node (lf 13282196226605860028456) (lf 136353804124246) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 3154255887) (lf 3277145) (lf 990902981514461258) (lf 3154255887)) (node (lf 131403384971407) (lf 7600815242275805528080) (lf 891816085010481208) (lf 131403384971407)) (node (lf 64327672045651) (lf 1135002771930857516) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974385) (lf 122608834625599) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 107212047745040) (lf 6272631652368769122316) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 6715371531134182948888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139083) (lf 7822239238048180518958) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147447) (lf 891794096455729172) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939724) (lf 10939367468) (lf 8560027921910960783380) (lf 8117414157133615939724)) (node (lf 1630403) (lf 8855392002071987912728) (lf 1630403) (lf 1630403)) (node (lf 123709957996704) (lf 1008908577555349562) (lf 123709957996704) (lf 123709957996704)) (node (lf 1139548161054703804) (lf 909832139229970470) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11342585991) (lf 3506487) (lf 127550328922168) (lf 11342585991)) (node (lf 3825541157) (lf 138546787221539) (lf 9002956954059747770404) (lf 3825541157)) (node (lf 44535523155985) (lf 1080956277062205480) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315742763) (lf 963886874261880908) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957261) (lf 3473761) (lf 1044949475577888848) (lf 5435957261)) (node (lf 7583686673) (lf 95667175669776) (lf 1044949469739221048) (lf 7583686673)) (node (lf 134704470319253) (lf 1135009369000722476) (lf 134704470319253) (lf 134704470319253)) (node (lf 132506990739664) (lf 1004396184787566604) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 3825410069) (lf 89620398571544) (lf 765688906225369100) (lf 3825410069)) (node (lf 66524816023593) (lf 1116976278525018136) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 113261375242286) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 1062954525352886292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564827) (lf 963877534318641198) (lf 1044916484390191124) (lf 1564827)) (node (lf 1035945575865442498) (lf 783712100156801052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892547) (lf 16107044928) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 1098969576328912934) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1106053) (lf 3457287) (lf 1044928579018416170) (lf 1106053)) (node (lf 15100813469) (lf 1008913531397734458) (lf 9003001981259928535060) (lf 15100813469)) (node (lf 1053955576127045770) (lf 102265050841116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443580645) (lf 1117015860944044096) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3227975) (lf 1044940129527726140) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1008926176385433690) (lf 1044928579018096682) (lf 1053944578863022218)) (node (lf 1728595) (lf 1116985074618204200) (lf 1728595) (lf 1728595)) (node (lf 62129722466349) (lf 8043735292514105196622) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3285391) (lf 1044956072647655516) (lf 14161207443)) (node (lf 16308953267) (lf 1134986279256588304) (lf 8707854098070271393852) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 123151745384492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159701) (lf 990868890211549196) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 33537051025421) (lf 1116999920173121560) (lf 7674692288364302270476) (lf 33537051025421)) (node (lf 9224227824150619963546) (lf 981868287690801176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 9298239972726016966702) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 909832139095752740) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 936846585403932722) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 138549404860480) (lf 7453286336677250744356) (lf 10773348921001831055364)) (node (lf 7315628109) (lf 131951865233436) (lf 7315628109) (lf 7315628109)) (node (lf 16040911015) (lf 131955220676686) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136196747268) (lf 3211601) (lf 1044957722384859206) (lf 81000834017453136196747268)) (node (lf 7315365933) (lf 8855121781696298680336) (lf 1044932977064607794) (lf 7315365933)) (node (lf 133605361344659) (lf 9150666016837537234984) (lf 133605361344659) (lf 133605361344659)) (node (lf 7449927727) (lf 9150593984532266614870) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408787) (lf 3506557) (lf 1099008064269221996) (lf 14295408787)) (node (lf 134153036513444) (lf 8855419019271705673744) (lf 134153036513444) (lf 134153036513444)) (node (lf 1549304248956256280) (lf 1008923970718318636) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139104933028053) (lf 1004393986301149204) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88521223348365) (lf 1135014318951071772) (lf 9002956940865608237068) (lf 88521223348365)) (node (lf 16980091037) (lf 1008889885857775640) (lf 16980091037) (lf 16980091037)) (node (lf 778319) (lf 131953610063926) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 1062972118612672548) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 122608834625592) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 16912769148) (lf 8560136017098110894116) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 9298140883638609985564) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905372803301) (lf 136354072559706) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3391835) (lf 1044946171204460618) (lf 5301985295)) (node (lf 1071961176664260750) (lf 79169132527632) (lf 1044938474622779448) (lf 1071961176664260750)) (node (lf 761941) (lf 954863182198259756) (lf 761941) (lf 761941)) (node (lf 7584194665) (lf 129755190755423) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282175639) (lf 107212047908880) (lf 7305649320498383061004) (lf 12282175639)) (node (lf 855784546461073558) (lf 8264898033328603856920) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675210) (lf 9297978763947629002798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 1004413777510744084) (lf 16712130775) (lf 16712130775))) (node (node (lf 778273) (lf 116561319460908) (lf 9002758786880050085908) (lf 778273)) (node (lf 178126521466884) (lf 9150548914451132366872) (lf 178126521466884) (lf 178126521466884)) (node (lf 876647) (lf 1116994970222952506) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 1004417077253636134) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11342651525) (lf 3522875) (lf 129757338239032) (lf 11342651525)) (node (lf 11342766245) (lf 963883583041880142) (lf 9003074047650059616292) (lf 11342766245)) (node (lf 53331750395921) (lf 95668786282536) (lf 53331750395921) (lf 53331750395921)) (node (lf 7181262891) (lf 1135023662652096588) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 3162467) (lf 1062972121565462608) (lf 10805715085)) (node (lf 4362444817) (lf 9150368766067990708240) (lf 1044956066809086008) (lf 4362444817)) (node (lf 134154714497172) (lf 117653516058668) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852679219) (lf 105012756152332) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 89620398735384) (lf 8560054939110678544396) (lf 1269787)) (node (lf 1531963) (lf 95667712540696) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 136351119769646) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775554793) (lf 1098959680724262932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826967) (lf 107214598045750) (lf 7453331363877431509012) (lf 1826967)) (node (lf 8486466157489704943750) (lf 10469343260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 119852807848000) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 105014769418282) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1062972119015325738) (lf 1597573)) (node (lf 303139) (lf 1335360) (lf 6936723459416915230756) (lf 303139)) (node (lf 59928820162635) (lf 10469507100) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547813) (lf 1135043453861691456) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3162443) (lf 1062972120223285308) (lf 11476885643)) (node (lf 3020251149) (lf 1080987068958376032) (lf 7674692304856976687146) (lf 3020251149)) (node (lf 12470512453668972429395) (lf 116559507521576) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 110016382146554406048989228) (lf 9150593980134220103758) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 1062970465587028060) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 117657408552976) (lf 8707773038774536716358) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 954876376337989676) (lf 8120967255) (lf 8120967255)) (node (lf 13724936103172250681444) (lf 1044957718492545036) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 51131384569877) (lf 878297595318222876) (lf 9002857861673805905932) (lf 51131384569877)) (node (lf 35738222026781) (lf 1134990677303099416) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 9150422830154240180278) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 936838888822538276) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 172037) (lf 3473695) (lf 1004423675128807474) (lf 172037)) (node (lf 15369281669) (lf 14228414548) (lf 891802890870915108) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 954848888547278876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 119860995244116) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3162451) (lf 1098987168514957382) (lf 702640716170477700)) (node (lf 59926403915789) (lf 85771570872336) (lf 9002902918560800620594) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 95661806960684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194319) (lf 9298276025712291807322) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876933) (lf 3408255) (lf 6272559594774731063308) (lf 10268876933)) (node (lf 134153036398740) (lf 702645107706527768) (lf 134153036398740) (lf 134153036398740)) (node (lf 104576584825608357357961290) (lf 1080987063388209196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114389) (lf 1004400583371014164) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682637) (lf 11275624488) (lf 8707908114877520871436) (lf 121506840682637)) (node (lf 516155) (lf 7896134288639582126104) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 9150539923744552026166) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 860280998456541222) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1368199) (lf 3244337) (lf 114362027737144) (lf 1368199)) (node (lf 8486322024707295297670) (lf 116559171977292) (lf 7748524313849688014884) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 783718697226567720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465828) (lf 138553498501216) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892722831) (lf 3539291) (lf 1062972121162809418) (lf 13892722831)) (node (lf 4362461229) (lf 963849490866208784) (lf 990900775847247928) (lf 4362461229)) (node (lf 696341) (lf 102258876825644) (lf 696341) (lf 696341)) (node (lf 132507192107241) (lf 860277698176778252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 954870333050617872) (lf 8560027917512914272268) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 819738698689380376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 95662612414510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 945837291984273428) (lf 16577781975) (lf 16577781975))) (node (node (lf 86441664369572614215221262) (lf 123158389325868) (lf 801722101290909716) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8855446045267516456984) (lf 1630279) (lf 1630279)) (node (lf 13060808272824844976162) (lf 9298140900131284402234) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 115457138689183988937637950) (lf 990896932522786854) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 92368641507460) (lf 3440961) (lf 891816085010505788) (lf 92368641507460)) (node (lf 127554691580068) (lf 1135020368882270286) (lf 936839987327336486) (lf 127554691580068)) (node (lf 12396644407632502292496) (lf 8855220874082240544808) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726059) (lf 1135024762163740748) (lf 15906726059) (lf 15906726059))) (node (node (lf 936836693155233932) (lf 3309923) (lf 990907373118521426) (lf 936836693155233932)) (node (lf 7583834153) (lf 9150404794865009737744) (lf 1099005860212703288) (lf 7583834153)) (node (lf 5839151175) (lf 138546787123244) (lf 5839151175) (lf 5839151175)) (node (lf 16577896691) (lf 846753702135431180) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361555) (lf 89620398833688) (lf 7748434228663000907788) (lf 10537361555)) (node (lf 67623924949035) (lf 819738699360550936) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 8265069182209072152622) (lf 53332555702301) (lf 53332555702301)) (node (lf 16712122600) (lf 860280998322323492) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214830105) (lf 963877534855512118) (lf 8560136008302017871892) (lf 2214830105)) (node (lf 58829979623499) (lf 1116978477548273692) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876069) (lf 138546787221568) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 1004411579963850794) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 936842187357421610) (lf 155653)) (node (lf 4362346521) (lf 13087752250) (lf 8707773011286746021908) (lf 4362346521)) (node (lf 12175328519691929477130) (lf 7600842270470639566876) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7852630117) (lf 1080980466318344256) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3195205) (lf 1004413780195098684) (lf 1006739467)) (node (lf 102816082649227) (lf 981902379597906006) (lf 8707709970787567370278) (lf 102816082649227)) (node (lf 132505178595473) (lf 837761893963087912) (lf 132505178595473) (lf 132505178595473)) (node (lf 15772246187) (lf 1080987063388209228) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3260777) (lf 1062964973599031378) (lf 5570453523)) (node (lf 11216124825265393434640) (lf 927820693310537744) (lf 9002902924058358759484) (lf 11216124825265393434640)) (node (lf 118211661586583) (lf 14630469676) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 909804096918732812) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111123) (lf 963859940656201752) (lf 936825693676175372) (lf 14698111123)) (node (lf 103916399583387) (lf 8855256894083166552088) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 8043744282121173909550) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255332443) (lf 122606552809508) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1204363) (lf 3277077) (lf 860290894866645042) (lf 1204363)) (node (lf 1368227) (lf 119857706909760) (lf 7453250307880231714852) (lf 1368227)) (node (lf 59929625469003) (lf 1134992876326354972) (lf 59929625469003) (lf 59929625469003)) (node (lf 7047274535) (lf 15033172044) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 3457357) (lf 1004417079401119814) (lf 24740957921293)) (node (lf 33538124898317) (lf 1117024662070427760) (lf 8707773023381373927466) (lf 33538124898317)) (node (lf 120410953392339) (lf 927833887450169384) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135039063399416036) (lf 8265123246295321624660) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10182981044251920580612) (lf 3252619) (lf 1062977062656868415) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 138548129792016) (lf 8707854105766852788298) (lf 16443138213)) (node (lf 8120868889) (lf 1117005965339246636) (lf 8120868889) (lf 8120868889)) (node (lf 139104933028083) (lf 1098955282677751820) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663780156267462668) (lf 107212853313564) (lf 7748542315054057996300) (lf 85837127663780156267462668)) (node (lf 35738221912093) (lf 123155503644696) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520860) (lf 1080963973643763766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 990882084351082532) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 1062972119552196658) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 14631329882) (lf 1062939679261130788) (lf 88859811120685952419553314)) (node (lf 43435743043599) (lf 1134992876326453276) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282160193960349040680) (lf 119861129461846) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 85771571798148) (lf 3342675) (lf 945866985240674378) (lf 85771571798148)) (node (lf 91277957943849737030778894) (lf 756683906530738192) (lf 9003001997752602951730) (lf 91277957943849737030778894)) (node (lf 7852433491) (lf 1008901980485435436) (lf 7852433491) (lf 7852433491)) (node (lf 16040911023) (lf 105014367084580) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822122132367603810436) (lf 878285499884830736) (lf 8707529812508821061644) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 8264843990133075312664) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1135043453861691436) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298276040563618513108) (lf 846758100181942292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6936696433977169445004) (lf 13086752812) (lf 6936714443421567451156) (lf 6936696433977169445004)) (node (lf 1564847) (lf 7896161310237346398232) (lf 1564847) (lf 1564847)) (node (lf 123709958095056) (lf 9150666024534118629430) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104664395965) (lf 122606687027238) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 120959097602104) (lf 13355901063)) (node (lf 3825541159) (lf 123158389325900) (lf 8117504231320823922724) (lf 3825541159)) (node (lf 1712209) (lf 92364077367336) (lf 1712209) (lf 1712209)) (node (lf 1117024664621449384) (lf 981897974504865868) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892968591) (lf 3375457) (lf 1004418179583852624) (lf 13892968591)) (node (lf 7583686697) (lf 1134986279256424464) (lf 1098989367538040888) (lf 7583686697)) (node (lf 7852433429) (lf 1008908577555300396) (lf 7852433429) (lf 7852433429)) (node (lf 132507124990184) (lf 1004393985764278284) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910037) (lf 1116999919636250640) (lf 8560036924712169029644) (lf 1677910037)) (node (lf 66524279136297) (lf 954846689523761176) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 1080959575597252654) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393785) (lf 1044940126843371540) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1826977) (lf 138551552344108) (lf 909808493555810324) (lf 1826977)) (node (lf 1468229559387742214) (lf 6420223628153316507676) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1876131) (lf 14362001472) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 1062954526560845862) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 286727) (lf 3285391) (lf 990896932791222314) (lf 286727)) (node (lf 6510092321) (lf 963877535123947578) (lf 8707809040083765051412) (lf 6510092321)) (node (lf 129206509461643) (lf 9297942725255005323292) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852564517) (lf 1008926169741606976) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3342661) (lf 990896933999181884) (lf 5033517067)) (node (lf 837765199679471754) (lf 1117010366271782998) (lf 6936777505910978658346) (lf 837765199679471754)) (node (lf 131955422773392) (lf 981877083783823400) (lf 131955422773392) (lf 131955422773392)) (node (lf 68726792478797) (lf 1135039055815114828) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3244397) (lf 1098993770618060882) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 1008885487811166224) (lf 8707800054874742849596) (lf 11289920815357025861650)) (node (lf 999917328870719638) (lf 16912449580) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9224480056519836713138) (lf 945832893937762316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 1098955282677432332) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 8043618169236979400728) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 8855446057362144362542) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 891817740586237988) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3391773) (lf 909832140035276850) (lf 1597587)) (node (lf 10773096719422698307588) (lf 131954482479168) (lf 9002776810074652622884) (lf 10773096719422698307588)) (node (lf 7315529805) (lf 117658213859356) (lf 7315529805) (lf 7315529805)) (node (lf 15638257863) (lf 117661569302606) (lf 15638257863) (lf 15638257863))) (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 990900776048754758) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 6715299469142098378768) (lf 846774590507515954) (lf 3020201997)) (node (lf 133605361377491) (lf 9150548923247225389096) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554573168868) (lf 9298239993616737894484) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268876947) (lf 3375485) (lf 1099005865245966440) (lf 10268876947)) (node (lf 16443220117) (lf 8855364976076177129488) (lf 9003074072938827055186) (lf 16443220117)) (node (lf 12691900407449786155032) (lf 1008922871206674476) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980549875) (lf 1004392886789505044) (lf 16980549875) (lf 16980549875))) (node (node (lf 103914386186381) (lf 981891931620196380) (lf 8117504218126684389388) (lf 103914386186381)) (node (lf 12685107357) (lf 954846689524023320) (lf 12685107357) (lf 12685107357)) (node (lf 794719) (lf 113261912113206) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 1044957720103157796) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 122608163455032) (lf 2617368583)) (node (lf 96218610196615) (lf 16107724912) (lf 7674692301558441803812) (lf 96218610196615)) (node (lf 131405666967755) (lf 8043735265026314502172) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905372803303) (lf 138552827412566) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301739535) (lf 3293529) (lf 990902975072010314) (lf 5301739535)) (node (lf 131403384938639) (lf 8855193839290336739344) (lf 909830483788398648) (lf 131403384938639)) (node (lf 7852433491) (lf 100059853537324) (lf 7852433491) (lf 7852433491)) (node (lf 62129856946281) (lf 120959097626716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 878301992559493136) (lf 6567779557548658819084) (lf 5838921751)) (node (lf 100617327796375) (lf 756688304577249304) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 8264961095818015064110) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986667575) (lf 1004411578487455764) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414155484147122316) (lf 13086851116) (lf 8707601874500905631764) (lf 8117414155484147122316)) (node (lf 1663171) (lf 9150539907251877609496) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1080966172667019322) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 1004413778718703654) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11342651527) (lf 3211577) (lf 127558314950712) (lf 11342651527)) (node (lf 7046766629) (lf 138551552344140) (lf 8707854084876131860516) (lf 7046766629)) (node (lf 62128917192783) (lf 1116985074618040360) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960523) (lf 981901273039798348) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389081661512728588) (lf 3490145) (lf 1044949469739343952) (lf 10035389081661512728588)) (node (lf 4362444841) (lf 7822203192758487072784) (lf 1062963868517138488) (lf 4362444841)) (node (lf 134705007206549) (lf 524332) (lf 134705007206549) (lf 134705007206549)) (node (lf 1990771) (lf 860285394758287372) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 878297595049787416) (lf 6936741460621285212172) (lf 10268893333)) (node (lf 66524816023577) (lf 1134990677302935576) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605901) (lf 119858445107246) (lf 68725718605901) (lf 68725718605901)) (node (lf 8121131065) (lf 1062930883168428052) (lf 8121131065) (lf 8121131065))) (node (node (lf 1826971) (lf 1008901984982138926) (lf 1062930883168108564) (lf 1826971)) (node (lf 963883583311200390) (lf 819740897712635932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892515) (lf 16643981376) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 1099000915765919782) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1044957720505810986) (lf 1138821)) (node (lf 10805780625) (lf 1080966176089964602) (lf 9003056024455457079316) (lf 10805780625)) (node (lf 1053962173196812426) (lf 837755297698627612) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638241445) (lf 1135030259721961536) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3260743) (lf 1044957721713770556) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1117012567442522202) (lf 1062942977796014122) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 1134999473396121640) (lf 50033618231379) (lf 50033618231379)) (node (lf 68726792233005) (lf 8265105228598277226574) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 3457393) (lf 1044956066809110620) (lf 12013756563)) (node (lf 12550824083) (lf 9664299024) (lf 8707908141265799938108) (lf 12550824083)) (node (lf 6510272597) (lf 131948912148524) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867109) (lf 1004423672578670604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 18143888187405) (lf 1135014318682636312) (lf 7748479264659274694668) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 1008889885857677336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 837769590544482358) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 909817291058266148) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1004417078058942514) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1335372) (lf 7748434241857140441124) (lf 10773348923200854310916)) (node (lf 6241755149) (lf 136349911810076) (lf 6241755149) (lf 6241755149)) (node (lf 16577781959) (lf 136353267253326) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098436) (lf 3244369) (lf 1062958376529264710) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 9150269686876188377104) (lf 1098976173398360114) (lf 7315234829)) (node (lf 8929206034056162730178) (lf 9298239969427482083368) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7449731119) (lf 9298167937122211463254) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657349) (lf 3539325) (lf 1099008059235991647) (lf 86321931657349)) (node (lf 134153036513428) (lf 8855446040869469945872) (lf 134153036513428) (lf 134153036513428)) (node (lf 1794139) (lf 1080981565829988396) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 860280997248581652) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638229) (lf 92369915838504) (lf 8560280119092047478796) (lf 103914654638229)) (node (lf 138551150198940) (lf 1080947480969445400) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843423) (lf 136351656640566) (lf 1843423) (lf 1843423)) (node (lf 114852675792886373586534460) (lf 1098983323445657636) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9666409167489918418951) (lf 3195179) (lf 111063492804664) (lf 9666409167489918418951)) (node (lf 8486322024707362447522) (lf 16913031292) (lf 8707709969688055742500) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 8855446047466539712540) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789388457) (lf 138553095848026) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3440987) (lf 1044957722653294666) (lf 9731956875)) (node (lf 1071961176664227982) (lf 9664036880) (lf 1062952873400696888) (lf 1071961176664227982)) (node (lf 7852499029) (lf 1008906378532012076) (lf 7852499029) (lf 7852499029)) (node (lf 7584194641) (lf 860268902083624972) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429659287) (lf 10939924496) (lf 7453223273088327909388) (lf 14429659287)) (node (lf 1107989974220161190) (lf 8855193843688383250456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191345281055680184474) (lf 8264979110216524578862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130743) (lf 936830092729516052) (lf 16712130743) (lf 16712130743))) (node (node (lf 221207) (lf 117660831105068) (lf 6936741465019331723284) (lf 221207)) (node (lf 178127595208708) (lf 8265123213309972791320) (lf 178127595208708) (lf 178127595208708)) (node (lf 942183) (lf 1135009369000869946) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 945860936248999974) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11342651537) (lf 3350935) (lf 134153237332024) (lf 11342651537)) (node (lf 128104447402149) (lf 1008919579315667022) (lf 6936741474914936373286) (lf 128104447402149)) (node (lf 62127843418129) (lf 783718699239850024) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040960235) (lf 981902372551442508) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940557) (lf 3195235) (lf 1098992666073096272) (lf 14026940557)) (node (lf 7583834157) (lf 819734301314039824) (lf 1062970465587003448) (lf 7583834157)) (node (lf 1098999269653364884) (lf 123151745286188) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986896979) (lf 76972189745164) (lf 7986896979) (lf 7986896979))) (node (node (lf 3959660571) (lf 107212584779800) (lf 8707628891700623392780) (lf 3959660571)) (node (lf 33539064487979) (lf 783709903146827800) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 138550143057966) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905708437736) (lf 1099000914557960212) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1564815) (lf 12215148598) (lf 7674692292762348781588) (lf 1564815)) (node (lf 1663051) (lf 85767007600668) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 123151745384512) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 122606955462698) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 1098983323848310826) (lf 1138823)) (node (lf 319523) (lf 1597504) (lf 8560036937906308562980) (lf 319523)) (node (lf 44535388921869) (lf 85767007764508) (lf 44535388921869) (lf 44535388921869)) (node (lf 1099008067021611172) (lf 13825065036) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 13624369291) (lf 3195211) (lf 1098983325056270396) (lf 13624369291)) (node (lf 7315234859) (lf 1117015863829921888) (lf 8117414162626811232298) (lf 7315234859)) (node (lf 12470404365078758055954) (lf 119858042454056) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 110016824868412175078228012) (lf 9150666037728258162766) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 3228021) (lf 1062972122370768988) (lf 1220629)) (node (lf 12685041829) (lf 119856431841296) (lf 8117504252211544850506) (lf 12685041829)) (node (lf 6510272537) (lf 963883575726948396) (lf 6510272537) (lf 6510272537)) (node (lf 13724936103172250681428) (lf 1062954524816015372) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 51131384569869) (lf 837759151358033948) (lf 7453376395475658784780) (lf 51131384569869)) (node (lf 68723839311931) (lf 10201169944) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 12214337590) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 945860936114782244) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3490079) (lf 1044940128856637490) (lf 303109)) (node (lf 1026913085091496068) (lf 14228676692) (lf 909817289648832548) (lf 1026913085091496068)) (node (lf 1695823) (lf 963856087936237596) (lf 1695823) (lf 1695823)) (node (lf 66528037642343) (lf 123159530176596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 702640716170477700) (lf 3195219) (lf 1099000917913403462) (lf 702640716170477700)) (node (lf 59927477723149) (lf 7600761199080276983824) (lf 9002920932959310135346) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 11677319212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194287) (lf 9150666047623862812768) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108257235077) (lf 3441023) (lf 666609714423037964) (lf 117108257235077)) (node (lf 1499191) (lf 702645109048705048) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 1117015860944044076) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664461525) (lf 105013293023252) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386137229) (lf 1080956280485314600) (lf 9003056020057410568204) (lf 103914386137229)) (node (lf 516151) (lf 8265069170114444247064) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 9298113876334496874550) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 1004396186532397094) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1630343) (lf 3326257) (lf 114355585286200) (lf 1630343)) (node (lf 1384489) (lf 116561319460940) (lf 9002902910864219226148) (lf 1384489)) (node (lf 8191291231262545068174) (lf 819747494782402600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579048063144) (lf 136355548954736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3178845) (lf 1098989367538212938) (lf 11745222795)) (node (lf 3154485265) (lf 981863889644126224) (lf 936859778536783928) (lf 3154485265)) (node (lf 7852433429) (lf 12482723884) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107217) (lf 738667311078342668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 8707601870102859120652) (lf 14429642887)) (node (lf 35737953558569) (lf 83567179038744) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 927837185984954414) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 1004418175557320724) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319067) (lf 131948911886371) (lf 7748434233061047418900) (lf 1319067)) (node (lf 47834057990151) (lf 9150593950447406153752) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892581) (lf 9298167921729048674362) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 990883183862710310) (lf 2056439) (lf 2056439)))) (node (node (node (lf 92369178378372) (lf 3506497) (lf 891816086688284732) (lf 92369178378372)) (node (lf 1400875) (lf 963886881576763476) (lf 1044926379994841126) (lf 1400875)) (node (lf 12396716465226540220432) (lf 819747495453573160) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040943819) (lf 1008926169741606988) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3342691) (lf 1004423677276291154) (lf 1204243)) (node (lf 7583637521) (lf 837748699823554576) (lf 1099008059235991608) (lf 7583637521)) (node (lf 7986667603) (lf 622636) (lf 7986667603) (lf 7986667603)) (node (lf 16846332147) (lf 1004406080392364044) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361547) (lf 107212584878104) (lf 9002812825677532119052) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 100065759117336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 9150512897748741242926) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712106216) (lf 1004396186398179364) (lf 16712106216) (lf 16712106216))) (node (node (lf 2214830097) (lf 1008913531129298998) (lf 8707709960891962720276) (lf 2214830097)) (node (lf 58829979639883) (lf 1134992876326191132) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315726437) (lf 963883575726948416) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 909832139498405930) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 945860936517435434) (lf 286725)) (node (lf 6509830169) (lf 102265520750650) (lf 9002920916466635718676) (lf 6509830169)) (node (lf 12175328519692063694858) (lf 8043564128240474112028) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 893029) (lf 1135023662652096576) (lf 893029) (lf 893029))) (node (node (lf 2885787659) (lf 3227973) (lf 936852082962071612) (lf 2885787659)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 8560226090190170095654) (lf 129205167055019)) (node (lf 132506252353681) (lf 11274813480) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023324234301610) (lf 1117015860944044108) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 1062964968028889170) (lf 82814444134824463330082835)) (node (lf 11216124835161132302352) (lf 954842291477413904) (lf 7748542341442337062972) (lf 11216124835161132302352)) (node (lf 135804116164759) (lf 15033172012) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315731) (lf 1004413776973873164) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627467) (lf 963877532842246168) (lf 990868890009927692) (lf 12550627467)) (node (lf 138001394393259) (lf 9150404799263056248856) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726983244) (lf 8265105211006091182126) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8255135803) (lf 860290893927120932) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1004406082942500914) (lf 1335435)) (node (lf 1400995) (lf 123156241842240) (lf 7674611236765148987428) (lf 1400995)) (node (lf 51132458688525) (lf 10469605404) (lf 51132458688525) (lf 51132458688525)) (node (lf 6912794663) (lf 16107044940) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3359055) (lf 945864786217418822) (lf 42333143965709)) (node (lf 59927477723179) (lf 1135043458626453624) (lf 8117504234619358806058) (lf 59927477723179)) (node (lf 133605092925651) (lf 1080956277062467624) (lf 133605092925651) (lf 133605092925651)) (node (lf 131957302051044) (lf 9150566961834990714964) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 1062977068226936936) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 927820693310636048) (lf 9003074068540780544074) (lf 16443138197)) (node (lf 8120967193) (lf 1135020364117164076) (lf 8120967193) (lf 8120967193)) (node (lf 136905641320661) (lf 1099000914021089292) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85837127663781805736230924) (lf 927831143905607708) (lf 8117477196528920117260) (lf 85837127663781805736230924)) (node (lf 68723839311917) (lf 131951596797976) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763703452) (lf 1116992771199598646) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366077) (lf 1004423674189283364) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 1098976173398679602) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 15033720928) (lf 1098968476816965668) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465414) (lf 7896134290838605381660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282196222757368004648) (lf 123159664394326) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1171471) (lf 3178841) (lf 945866978798223434) (lf 1171471)) (node (lf 96218744414351) (lf 92368640737296) (lf 9003056040948131495986) (lf 96218744414351)) (node (lf 5704933397) (lf 1080959575597105196) (lf 5704933397) (lf 5704933397)) (node (lf 16040714415) (lf 122606687084582) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 734172510832263184) (lf 9002677717688710758412) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9297861658262689251352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 819750793988456494) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023543) (lf 1004406080929234964) (lf 2023543) (lf 2023543))) (node (node (lf 8117288054694580748428) (lf 1335340) (lf 7305649324896429572116) (lf 8117288054694580748428)) (node (lf 4362575929) (lf 8043735262827291246616) (lf 4362575929) (lf 4362575929)) (node (lf 123709958095008) (lf 12482773050) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104127525053) (lf 860290894061338662) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 122610311200824) (lf 13356032135)) (node (lf 7046766631) (lf 131954482479180) (lf 8560226089090658467876) (lf 7046766631)) (node (lf 53331750412365) (lf 954855485616783400) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925227) (lf 1080977167783411788) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 990906273606893648) (lf 7600842263877932630150)) (node (lf 4362461201) (lf 6715398548333900709904) (lf 945870276460675128) (lf 4362461201)) (node (lf 134705007206611) (lf 1080966172666970156) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507124990160) (lf 860280996711710732) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 31338296188949) (lf 878287699444989976) (lf 8707610877302113878028) (lf 31338296188949)) (node (lf 66524279136281) (lf 1008889885857513496) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294605) (lf 1116988373153087534) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926621122617) (lf 1044916484390510612) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1269911) (lf 11678277678) (lf 936830091722686484) (lf 1269911)) (node (lf 12027736550504854511622) (lf 756690503600504860) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925351) (lf 14630469696) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 1062972118746890278) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 1004423674591936554) (lf 155659)) (node (lf 10805813401) (lf 981891933633462330) (lf 9002956945263654748180) (lf 10805813401)) (node (lf 1053962173398212802) (lf 819740899189112860) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 827429) (lf 1080983764853276736) (lf 827429) (lf 827429))) (node (node (lf 9597722763) (lf 3162439) (lf 990895278490615868) (lf 9597722763)) (node (lf 1053944579064422562) (lf 1117010368419266646) (lf 9002812842170206535722) (lf 1053944579064422562)) (node (lf 1080987069898670224) (lf 1008898681950699560) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727060930637) (lf 1135043453861691468) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3309933) (lf 1098993765584724050) (lf 14161191059)) (node (lf 12550856883) (lf 1080943082922835984) (lf 8707809062073997606972) (lf 12550856883)) (node (lf 1108007568553951382) (lf 116553870311468) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 1004418175020449804) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 1080971123154092056) (lf 7305757406889440149516) (lf 1286173)) (node (lf 9224227824150620029098) (lf 9150422813661565763608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 9298167915131978907694) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 891802892548751396) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 909824987639660594) (lf 7158066364012550996100)) (node (lf 10773348923201055662114) (lf 136350381572160) (lf 801730897383931940) (lf 10773348923201055662114)) (node (lf 5436448781) (lf 119857237147676) (lf 5436448781) (lf 5436448781)) (node (lf 15638257831) (lf 119860592590926) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 1004423676470984774) (lf 81000833945388945089052676)) (node (lf 7315234853) (lf 684626312492679184) (lf 891810587452309554) (lf 7315234853)) (node (lf 120410953375891) (lf 8855446054063609479208) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 8265123247394833252438) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 3391869) (lf 1099005860212703327) (lf 117108257235091)) (node (lf 16443023509) (lf 8855391997673941401616) (lf 9003074078436385194076) (lf 16443023509)) (node (lf 1549304248285167640) (lf 1080980466318344236) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16443662549) (lf 860278798225293332) (lf 16443662549) (lf 16443662549))) (node (node (lf 121506572230797) (lf 1008913529384468508) (lf 8707800028486463782924) (lf 121506572230797)) (node (lf 16980091067) (lf 963853888912982040) (lf 16980091067) (lf 16980091067)) (node (lf 778331) (lf 119858981978166) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 1062954526426628132) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 108864469516344) (lf 4764852231)) (node (lf 127005338443943) (lf 16644333688) (lf 7748479277853414228004) (lf 127005338443943)) (node (lf 114912858300559) (lf 8265105201110486532124) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789404841) (lf 123159932829786) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301723147) (lf 3342681) (lf 1004423676739420234) (lf 5301723147)) (node (lf 855780147877691534) (lf 783705503087034384) (lf 945859281344233528) (lf 855780147877691534)) (node (lf 5704933397) (lf 12214255660) (lf 5704933397) (lf 5704933397)) (node (lf 70926084186217) (lf 127558314950719) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893331) (lf 837759150552727568) (lf 738667308461096972) (lf 10268893331)) (node (lf 135801968418983) (lf 92369177608216) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 8855256906177794457646) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130803) (lf 909832138022010900) (lf 16712130803) (lf 16712130803))) (node (node (lf 8117414157133615890572) (lf 113260637044780) (lf 9002749779680795328532) (lf 8117414157133615890572)) (node (lf 1728707) (lf 9298113859841822457880) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 1116994970222854202) (lf 876645) (lf 876645)) (node (lf 1139548160517701820) (lf 936853736994242598) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10268844165) (lf 3359035) (lf 129755190755384) (lf 10268844165)) (node (lf 57728185999397) (lf 954876381639639118) (lf 8707908128071660404772) (lf 57728185999397)) (node (lf 53331750412305) (lf 1134999473395957800) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266891) (lf 1008922871206674508) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956877) (lf 3514795) (lf 1044957723055947856) (lf 9731956877)) (node (lf 3020234769) (lf 8264925050528321617936) (lf 1098992666072973368) (lf 3020234769)) (node (lf 134155184283858) (lf 5100797996) (lf 134155184283858) (lf 134155184283858)) (node (lf 8255348851) (lf 801717705861644300) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805780629) (lf 878301993096364056) (lf 7674611223571009454092) (lf 10805780629)) (node (lf 66524279021593) (lf 6715398552731947221016) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398229021) (lf 123156980039726) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034793) (lf 1062972117538930708) (lf 8658034793) (lf 8658034793))) (node (node (lf 1237135) (lf 1008913530592428078) (lf 1098959680723943444) (lf 1237135)) (node (lf 1035941177349128326) (lf 837755296490553372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990891) (lf 16912449600) (lf 1990891) (lf 1990891)) (node (lf 1126035162746568894) (lf 860285396771553322) (lf 1126035162746568894) (lf 1126035162746568894))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1062954526829281322) (lf 1204357)) (node (lf 15100813465) (lf 1116999922454822970) (lf 9003074038853966594068) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 9150422815860589019164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443613413) (lf 1117024657037197376) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3293511) (lf 1062954528037240892) (lf 11476787339)) (node (lf 3020251173) (lf 1135026965952036954) (lf 7305757423382114566186) (lf 3020251173)) (node (lf 63228026216531) (lf 11274911784) (lf 63228026216531) (lf 63228026216531)) (node (lf 110016824881924623630630988) (lf 9150548944137946316878) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161240211) (lf 3482023) (lf 1044957723861254236) (lf 14161240211)) (node (lf 16308986035) (lf 113259361976336) (lf 9003056046445689634876) (lf 16308986035)) (node (lf 8120885333) (lf 136347495530540) (lf 8120885333) (lf 8120885333)) (node (lf 68727597867093) (lf 1044940126306500620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537050976269) (lf 89620667007004) (lf 8560136003903971360780) (lf 33537050976269)) (node (lf 1548349) (lf 1080947480969347096) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 837769591349788726) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 1004413778584485924) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 106501) (lf 3408159) (lf 1004418177570586674) (lf 106501)) (node (lf 11342749829) (lf 1597516) (lf 9002812838871671652388) (lf 11342749829)) (node (lf 7315496973) (lf 138548935098396) (lf 7315496973) (lf 7315496973)) (node (lf 16577781927) (lf 138552290541646) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3293521) (lf 1062958370959122502) (lf 86321394720907)) (node (lf 33538124849165) (lf 702640709660016656) (lf 7748479285549995622450) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 819750793317302316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194347) (lf 8855446081551400173658) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537345173) (lf 3359103) (lf 1099008066416705644) (lf 10537345173)) (node (lf 134152365310100) (lf 9150666003643397701648) (lf 134152365310100) (lf 134152365310100)) (node (lf 51133398278219) (lf 1008926169741606956) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641205973) (lf 1004396185324437524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506840682645) (lf 819747502097350696) (lf 8707854071681992327180) (lf 121506840682645)) (node (lf 1564735) (lf 1116976278525280280) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 1080963973643862070) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 1098968476817285156) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1171591) (lf 3359023) (lf 111057050353720) (lf 1171591)) (node (lf 8486285992611741450374) (lf 113262784528460) (lf 9002857874867945439268) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 9150593952646429409308) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835899561) (lf 131956428636256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956871) (lf 3473755) (lf 1062960575552520266) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 79169937834000) (lf 1098981670956531768) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 1116992771199516716) (lf 6241820693) (lf 6241820693)) (node (lf 7584161873) (lf 666609717040283660) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282159251) (lf 13087408144) (lf 7674584201973245181964) (lf 12282159251)) (node (lf 1107989974220161174) (lf 9150341748868272947224) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 9297996778346138517550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880279) (lf 1004417076045676564) (lf 16577880279) (lf 16577880279))) (node (node (lf 221199) (lf 119857706909740) (lf 8117333085738890510356) (lf 221199)) (node (lf 178127595274244) (lf 9150566928849641881624) (lf 178127595274244) (lf 178127595274244)) (node (lf 942187) (lf 8265105217603160948794) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 945847187588923430) (lf 1007727) (lf 1007727)))) (node (node (node (lf 756688309946728580) (lf 3375425) (lf 134148203995192) (lf 756688309946728580)) (node (lf 15637749927) (lf 1117005970372755534) (lf 9002812839971183280166) (lf 15637749927)) (node (lf 62128917192721) (lf 7600842277067709333544) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846266603) (lf 1008923970718318668) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817677) (lf 3228003) (lf 1099000918584492112) (lf 114909770817677)) (node (lf 7583670289) (lf 7822239221555506102288) (lf 1098999263142838328) (lf 7583670289)) (node (lf 134155184283796) (lf 131948912050220) (lf 134155184283796) (lf 134155184283796)) (node (lf 8255332403) (lf 122604942196748) (lf 8255332403) (lf 8255332403))) (node (node (lf 6107144219) (lf 10939990040) (lf 9002776796880513089548) (lf 6107144219)) (node (lf 67624059232299) (lf 8855220865286147522584) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767837) (lf 1008901980485681198) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905708437736) (lf 860278799299035172) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1826959) (lf 13087719478) (lf 7748479269057321205780) (lf 1826959)) (node (lf 50033081294923) (lf 1008892084880769052) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990819) (lf 131948912148544) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 860290894329774122) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1098971775352168490) (lf 1204359)) (node (lf 352291) (lf 10939367488) (lf 8707610890496253411364) (lf 352291)) (node (lf 6241755211) (lf 1008892084880932892) (lf 6241755211) (lf 6241755211)) (node (lf 1892455) (lf 14227767372) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3244363) (lf 1099000917242314812) (lf 13624500363)) (node (lf 33538124898341) (lf 1117015865977405536) (lf 8560136020396645777450) (lf 33538124898341)) (node (lf 12470512451469814947858) (lf 123156577386536) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 139104396091627) (lf 8043744303011894837332) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190542357) (lf 3277173) (lf 1098999268176199772) (lf 46731190542357)) (node (lf 12685041813) (lf 123154966773776) (lf 8707800062571324244042) (lf 12685041813)) (node (lf 8120885273) (lf 981897974504865836) (lf 8120885273) (lf 8120885273)) (node (lf 13724918087124272316500) (lf 1062926485121916940) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85837127537679366701088780) (lf 878304192388087836) (lf 7748524300655548481548) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 113259898847256) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520916) (lf 100060658925622) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727732084829) (lf 945846088077295652) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1155205) (lf 3522847) (lf 1044957721042681906) (lf 1155205)) (node (lf 1368103) (lf 14362001443) (lf 936838887815708708) (lf 1368103)) (node (lf 44535523139655) (lf 981870486714155036) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 131955623329876) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79174300680324) (lf 3227987) (lf 936859785985917002) (lf 79174300680324)) (node (lf 1433647) (lf 8855139796094808195088) (lf 8560226096787239862322) (lf 1433647)) (node (lf 1744981) (lf 95662612267052) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 9298240000213807661152) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295441557) (lf 3473791) (lf 6936642381429482881036) (lf 14295441557)) (node (lf 31339772796967) (lf 702645109854011416) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1135030259721961516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549861) (lf 81370236256276) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572181645) (lf 100066497314860) (lf 9003074034455920082956) (lf 121506572181645)) (node (lf 516143) (lf 8855364980474223640600) (lf 516143) (lf 516143)) (node (lf 6510321745) (lf 8265105215404137693238) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180221) (lf 860285396503117862) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 122609505796152) (lf 11208351879)) (node (lf 2751782949) (lf 117653516156963) (lf 7748542328248197529636) (lf 2751782949)) (node (lf 8781650092566125297806) (lf 837761893560320040) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080992019110461608) (lf 138555109113976) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3244381) (lf 1099000918181838922) (lf 13892706443)) (node (lf 7583686701) (lf 1008885487811002384) (lf 990902974870536248) (lf 7583686701)) (node (lf 7852499029) (lf 102259682132012) (lf 7852499029) (lf 7852499029)) (node (lf 132507192074449) (lf 1004392886252634124) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905047) (lf 1008913528579162128) (lf 9002749775282748817420) (lf 14429905047)) (node (lf 35737953558553) (lf 10200907800) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555817045) (lf 954858784151830574) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 990896931314827284) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319063) (lf 131952334995500) (lf 9002812830075578630164) (lf 1319063)) (node (lf 1468229559387799623) (lf 9298167903037351002136) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1925349) (lf 622656) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1004423674323501094) (lf 2056431) (lf 2056431)))) (node (node (node (lf 92369178460294) (lf 3522881) (lf 1004411581171810364) (lf 92369178460294)) (node (lf 32438747504683) (lf 1008922877850550356) (lf 1062940778772758566) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 819747496258879528) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943787) (lf 1080983764853276748) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3178857) (lf 1044950575089516626) (lf 3422724115)) (node (lf 7583834129) (lf 102264245534736) (lf 7453376421863937851452) (lf 7583834129)) (node (lf 5839151127) (lf 13825065004) (lf 5839151127) (lf 5839151127)) (node (lf 16443662547) (lf 891789698409218060) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550643867) (lf 927831143637172248) (lf 846753699786588172) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 7822239225953552613400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 8265096203806836424750) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056315) (lf 860285396368900132) (lf 2056315) (lf 2056315))) (node (node (lf 4362346525) (lf 1116999922186387510) (lf 9002857866071852417044) (lf 4362346525)) (node (lf 12175328519692063703115) (lf 6862972507520915324956) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7852597349) (lf 1008919572671742016) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 909820589593149482) (lf 8657969249) (lf 8657969249)))))))
set_option maxRecDepth 524288 in
private def p38831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15562db85548ab316dc2ac5349879a4d222e2c5b50b8917262da85c8a8f70f2ca3d54918c324ffaa23c3cf288d50de1139436a72316e49c853a387864e8aa47c6bd0dd152361859411024d0b4e12982590c660b4a41bc83703b5249e01d83d690d3249c4345485a90a1c7aa45c6bd0dc9522638f948787ae52164458920a90703fca285481904e2482a3fc69f0d4217e2a3ec18926fd0b363f782cd03f151ee033863907e551e607080dd005d51de1e1875502a60d5aa3ac5970b8d51ce17782f1161d51c63c685950f9912e61e784b8a8df0f1406c9380a8db088c02194490bba0312a35c2230c5e500c0098258a8d3062406a81f8a8cf18443305465840223c40d08833910220caa31c78f071d51863178660a8bf1494290851717a1517635c86b70bf12d361e1815306a52d2ea2e945f169a0d845a5545f86da0d9c63e545d86de0d941b58b7a8cbb18bc32e545b884210dc8d5545990be220aa28c03b024a506c1eb44b98e1612e21b1c36328a1308e1e784f2982f33a46118c1707322feaa2bc21702e112e608c84b897332e6462b857318852e662bb85811d0d2e3e5cc8b8f07322daaa2aca310736285aa21c3cd0d0a17e2674d44319f20e6c674439187820e42a29c04300b601da641c2170b8d0d8e1b1836906be320a1b1cc9306c6369aa28cb8716ae0d745cc544f821e12eaa26d4452891512e18d802f050a061c1c9544980b60962a23c5b70b7212d2a22c6370c661fba185c2210615510e1cf83a51b9d51061e7810f097150fe3c78390a87b0f3c25c53458fd21f9c9a2543b844a18bc12a439387820e4aa1cc3c10f1e0e4aa1bc685013e0a4aa1ac59b09210b561e282d4a86750cc8b6829d233150ce159829922e94d36158934ca8631804323542f85a250b636286c10bf114be27d852e8507087c0438282a8572c5461380a519f9214e1548852a853147c28e8e58a84f509ca148421236d50a620f9427a35210cc8d34e8d8fba1dea73fce7f1d1a158c74254258fe61ebaa11c1550a1d508601b941f8c0e0f62429c4370c0e19ac10f8087006e0a0c42983d89117238c445541da71a0492413c8e3104d506e446882990ea20a29acc63926b15066308862f0479505e3fb83c888ef16b43ff84770b815056216860707a9504e30287a70d39504642f8822a81f08f43f7540d879616ec2dc83f2a8170b5c04c80e508255026046828090bf24a442f54078bf21c943515405823212f21a3c3bd068d500e30a80c4a80318549ffc04701894ff604a8410a7f716e435693f9805e05ec0fc48579272215a9fbc8e7105b24c4416423d8f161e242fc40c5844608f2060c0c1002a031212bc22504ad4fd604a8412a6b308949ac53f3a7e6108c21091aea7e74c7c21b91a2a7e305dc2a0445f8b76039422f53ef812a10529f6c7910956155a9f5c433086a46ba994d1ad086e4ca29f4c6110cf21a9a9f3c87d11db23bc47653e5808a042c01753e38f0e05e41be53e187821e5c9efc6b70fdd4f762da85990b8d073e2db83c10f321fba0e6c1cd03ba073a485c5db12161a729edc4e501fe049a119c60304654f66313805307c94f5e07a807aa7ab1af437353d381ea02f29e8c21b108208ca9e7c49309dd4f363c787eea797070c06153c9843608ca9e3c90d10894f163d284390d394f0e4038882a7831f1c35453bf84da0a5c99f53bd8bc617741f7490b921624a447953bb8f4a138c39053a5843600d49d253b98382169a9dbc6690d354ed610d829f04694ece33582a90d354ec60b18124904b083c0b8480d911220344128126a75f02ec0d481b303f14eb61ea869d2757221c486c92512194ea60dc93a781e602ea9d0c7a70e41214e9d08852a74b0aec11a53a38ebe057c1ab489b91364e864948882846300dc10f82a10c1e08c29cfc01d002a023c07a8079273b05bc0b681f8a737182c01d84e507b14e6636d87eea72f13449cac101024d4e4e3068234a7231d7c0af850ea71f049c9c6c8472717244c412538983b6234c4988836a70f1dcc3f753858d761b9a9c1c67b0bf200a414953818d7a0b529bfc78d0aad020604980ba80ff0204009807e8b9716d42e5537b879a4dea9bec669084a1a729bdc685013e104a9bcc32b063a477a9b9c797071d001e003800526e5042e085810903f1117e363845ea6ef0f1416953758b761b1c23153738de60c2a9b8c5bb08bd4dbe428889791c6225a447c9291135201e403888e914b20bc48b88a4a6db24a4429536b82aa07e2460c80d11814da600089018c460f8a404c809120122464048890a6cf1da43235365913624a4485484f9256213a167c3c5059d2136494884ca6c71894323536191d6207e48b881e8d5b05640ae802e8d531ab42ef86a882b7056c0ab802ea6bf05440a7802ea6bb1e340c08556a6b71b9c30886e8a6b3019c12c535790de24e4496535580d601c40175353855e0ab414b9174a6a30894163828ca69f49cc15a915ea69b0ad414d92a0a697148c290851517a54b7e36b86d525f139e621a842325bd2ede5db8e870a3a39e29a4c17d03021052971c423086e4b8a9a3c5ff0ed61c629a2c1ab036e07e29a1c225004617ac12d534183c207a40e5533f843608c299dd33b266e4cf6712847716294cee71393399cae11cc590533788e211a4718520b8986134c905533589b60f4a999c20d0791) (ReplayFast.packedGroup 6 0x68a09ec6630bba1992097c12f027a00baa9ec03f017554ee252850eaa471b1ca9155398d060a4aa9bc7810f6154d6a8d81a0aa671a3ca5a4c57aa66315c2c28e86aa6715f42bc8c42aa63010403c552f82ae0d4aa96d3eb00f154ae45588eaaa53057c28854098fea5022a93d47905a954961e783cd0aa9548e07282d488bf117ca1b882ea7e301b4039935f27e200ba457c821115d54860c281f8aa3f07a49b84dd98f061e046ec551da966068aa8dc83110e152d60ba8783296a068aa8cc60107a9545ea5987aeaa2b05dc29f483f901220fa417c0e5105d544e0589511903a2232a87c809110954363f187ceaa17027c14854e587825392a84c04127d600baa83d3eb00ed541631a83f0aa0706042c781caaa03234c47354ffa9920f5aa7ec05b005d1c163828760a9f705ec0be9354a9f302e49fd54d382ea534aa7bc17b02fa00baa7ac18303f153ce0aa8510a9a70e8ca6948a991a622a2a1cc17f287153c609c8170a9df02cc34e94ed903a2442a75c7570fdd53a61fb94e78d6a1122a72c7930722538e38287eea9c3202442154df8de620f2a6ec78d0b1a1f3aa6dc1750736068aa6cc57d0fea1702a6bc7df072553560ba94d38f060dfaa68c67b051d45be156916ea6d716e49b554cf923e21e2a66c135025600baa65c2cf05aa1b0414954c990962232a63c58d0b8d53163c383f70a81530e0ad8358a98311942e254bf8f32156aa5ec55b0ab212942d454bb82a60d5aa5cc045017952de3c9818306320e523f9c68f0fe616140bb878107ee1ec4a518540a96b1ec4a59c833126952c60a98358a95f016c12b5409a8121702a56c62f04ad52ae109859b0b9152a610985caa94f06042ac54a58c720fc2a51c875126552869e3869ca93f083c09c81c6a93b062c3cc8558a937047c0d0549981b24ddaa4bc59b2831525606c9416a7cf4f9c2e0549382a605c2a3ac03f28e70254061546983464fdc2e0544d9062068aa25c805110550be10c85c6a84308642e554198426171aa0bc6bd26ed20be3639376903f207c417540b91822222a04c7b1123e239aa03c88b10714fc60978170a7d7015c02c81f8a7bf1aec23053db8c1652229ebc6bb0dc54f463c08930a78b1af416853bf923e1ed29ddc22928954ed630593d0859b0f1416653af808a4eba9d4c617280d0b4e11282d2a73f0f14a175393844a51329c1c3cd28154de6048939ea66b089c9c153338c0a4eea994c60527892d2e9f59328928716d4a3a494185da51ca49fc5b728d124f621b94208f171e2c9ef436396960d8a49dc225283124e61dc9416926f19cca0449318b5e4fc2497c039272524ae30693b48467086c1194929807e4ea2492c03b27b5245e01f93d691df180c9df48e386524de2116c21b04590a0610f82808b8316b42e04349877a0d22124c21d0491091610e8244848f0874123434b877a0d2a162c3bf058908be10d822e846b086c11a430d84420c3246cc3b926650f261dc83c8910300ec99a453d8b5e14f22a0c5af0a8111262d984488a7716bc29d48219102208243fc88110fd21ce440887283b723bc0ed483191de20c2456c8ef115921d647788d8802321d4008485d90ea2172425c8751095207643a881c90cb21d4432480f91c6203a466c8e3119922de47188b69037238c40d48c391c6230a02ac91700a9245648b89149157245c45541079262041a48fc931125d234e49888d291eb24e447a481192722042468c93911a1229e49c88a690df24e443748679272219a489c913123d238648988e09197244c46548df924a237a45ac9251169227e492889e90b7249442d4819924a2062464c92b119122ce49588b290db24ac43648599256216241ec929107920164948804917724a445d47db927e1f6a47ec9430fb523ee49d87da91f325043ed48f7927a1f6a47ac9370fb5176e47c85da91e723dc2ed483f91ea176a41ec8f30bb520ee47e85da907323ec2ed41db907a076a41ac83b03b5208641f81da902720e40ed4811906a076a083c821020d0156409805480232044008480f901e0042405c80b00212016402801086fb0eec1be437f87760dfa2a1c5af0a8514fe2d7853e888f16cc223520b89b6482aa3ec5b728f951b6139946ca8d709d4a3554638782518a9bfc5b726fd514e1399452990716d46415449844a5122a11c5b92845510e1139442a87f0f04a1f544f879e513a23bc20b08ed4ff61e693fca80b1c2ca0253ef879a4fba9d2c60927494f7610993dca77b01749de53e387764f8a9fac3cd27e94fb62db93eca7030f149c0537387824dca9aec59526b90b461e282d085af0f1416b44638b76118a146c22705190a461138290851f089c14745538b6e154a20bc3cd082d10461e68410881f0f34207445d8b76117222dc5bb08b511862dd846086ab0f0c1aa435987860d621adc3c306b512d61e784b4872b0f041ca438f87820e3a1c6c3c107190966112825884ab089412a425b844a096a149c22705254d4604b9350897b0f3c25e44b7879e12da129c22504a50fc61e583f08a2716e428945118b721442287c5b90a1d0d4e1e1835286af0f0c1ab431b84520c6a14ac22705290fce1e583f287df0f2c1f743eb87960faa1f6c3cb07d9104e1e68412882b0f3420a44bb879e12ea285c5b90a1514362dc850c8b8f16d42e3455b8b6e156a2abc5b70aad)) (q (ReplayFast.packedGroup 6 0xd0caf28fbf800e3ddc5f795e72b7d0d0e0038f770c1e0d0a6e7c18f0782066c1da8fc686870d0c6e74ec98dfe1d121a1c4db0685373e0038f77068600e411a8849104e2e2c5f6c12502d63f0a1bcc6f306f23efa5c5c10101fe3f543598fbe8ecf147c24f46b387820f0c1dbc1190e160c6a1bdc6790d450de61e083c30dda1bc418d81191fa90d0e79795bd1fca001c7bb8b8b065a3fa4306837906863b8415d8dce86f30cb47f483c10f3a1e941da81c11fb50d0e79795bd1fca2fb45c5831f1f7e0cb47f486f3000e3ddc7e183971d921f8c1e083b707861fa41e280a3037a2fbc1da8fbb0f920a8c2ae8cbb19b633345f8837b06f20d0c0d2882b2baa183410d876706ca23d411786b32afd56f60038f772b7a579caf2c2971f7556f6ade8b8b065a1fa4aeac77919f156f65c5832d1fd21db47e14b8b800e3ddc1e083c31f8e3f845c58fbf064e04347e18fe90636183437695bd2baa08d442389132baf1db438f55d5800e00f47bb55bd87820f0c086831b0e163f5419384c51fd1528626687209b9f2fb40038f77274a10dca504bed8cd6575c7dd4b8b800e3ddcade8fe50c123f1c7f08fc304d608bc420936d171656f47f28fc71fc2001c7bb83c1078a3b8401a95d51976336c7dd8dcf2bae0bac5f655bdab7a3f1aaf1c22d04d63f0aaedc22d2ba602c2adecfe10782336caf395bc9fc3001c7bb82b9053e57a26e7c0071eee18249d295d71092211440d890d086e02d41d1869c97db001c7bb93a5108a243430484370d352e3e70b83671b492e2e1e08cdb17de56f2003cbed008e57c45f68bef1f763f0c1e083c30fd23f840038f2f065e0c8c1948fe90eee3efc7e3876b182e0dd46cd81371b9e0d7c5c740079f862e2c003832b2b730f1c7e3400797163f847e187e91fd21ddc2ff876b2b723f0c1e284dd078e3f1c18e8fbf0de6578c38f891910be001c5bcc35f2bb60b6c1798af300ea2de2aedcb6b199201d41738ae2ab733fa45f68bef1f763f0c3f194911fca00ec27295e31f7e0c747e387cb054e1e9c6a24b8b823a3f845f68bef1f763f0c3f687e92b722e2caed82992bca3f1c07a832b1f9e1ba47f487770dae1dac70b55db97da2fbc7dd8fc307820f0c3f48cdb199a0d9c67c8777064a0cacaed8fbeabcb3f845f68bef1f763f0c3f483c505323f1c1958fe90eee1dac58882dd1acd2e2e1e083c517162dc413f8b5c97df0f041e295d097db3f0c1e087e9078a3b845f6832b1fd22fbcaf295ef1fc21ddc3b58dcf1ace09fc7dd95e7056a3f92af7c2792bdb010ca0155e597de3b845f683291e5e00cc1958fe9063a3efc7e195e52bc618147f295e705363eeaaf2c32b1fd20ca426e8f2e97df2fb45f795ef1dc20ca4797803306563fa418e8fbf1f8657b4af255ef86563fa47e183c319f233343b583651fc209e46304bef97de2fb2af6c32b0c163fa25f7c32b2b852fb67708fc30782078c0f583c31f8e57bcaf6832f1e5e07140cb8bed17de2fc41b0839d182e1cd45fe55ed9dc23f1caf78fc303c607acaf68f2f038a065c1e38bf0abdb3fa477095ef1f861fa402495f11fc21ddc3b595ecabe309e4a0155ed8782305caf6813716d557be15e82a52bd157b61e195eb99f20d7c66b55e99fca3eecaf3c3c1078a5342af2c4dd2bc71bcc07f95e10616218c42f8827123204941b6871eabc30d841af812529021c7aaefc5fd2bbb1b4c34d55db86ea3f1aaecc0870165575e1e083c50cce19a414a809f1f9557561ba866b0505574e40c8844aba3024c14655cf8332049aae6d38d2791572e3f4877aab93188ca1855c78c5a0fc2ae2c6f9020a127aae1c7e90ef157064898846ab7f3f9415d8ee0ab7b0dd47dd55bb8dfe513aadcc1f103c605c2adbc7e90ee956d609f8170ab670f0c1e295b180b6094aad7c4810b954f7e24293deab5b0eec3c188f4ab57219c43b55a9807a0f44ad3d4c9267d5696113822505a1568e32c86e4a9c71c24a7155a18f061ec2acfc0390459567605381fd0345566e10c84870b915666395873d2859565e24185caab2b086424385caab2719ec351559183ce156aa73c0d329cd563e3f286e491db23b443a85c103a21502ac6c18b0f32155aac5c0d501ae00baac4c17d02f6561e0378069005d56160ba878306f9560e3fa85630b811d362b083f708ce4c720a6c74d029a0d22ac0c3ab04fe5352abfc84b107555f630783d68cc705d41d18662a96b0e8ca5a557b8ac63a02331c66329a954ce1d19532aaf3056c017831106ad55de3568510a7cb024c11393e4aaeb024c06155738bbe196aab8c36702921d2c1a4556f856a0abc8a7556da3160ab492252fda5fa4be43b69330a5fb1da43b892fcaad7147c2928ea0aad32e94ab3d4291c8d5546aa88ba8aa2b1e04a8a556582be144aab1c563168d5586aaf8e4b0a4e2e8aaafc51b0a3a2ea2aaed427084610dc992555b8a4e2edaaacc117022607e2629c5790af615846295557894a142aaaac1430389554e2918e40aaa314845d0554fa976054c18f8170aa9b005400e807caa9705fc1d681c4aa93163c2e4554782fe0e4aaa2c7930f2e4d6c2fc4be397c6158c5eb4e8b9d163af2aa1c6c701ca11820dac1b502155506049953f8cf60a42a8dc291012e024c07d5439876250e274ec46708e62c5a332c6651d173a2c2338e9c8ccb11c47144663aa36) (q (ReplayFast.packedGroup 6 0x134c8968f65222558862f386a2ac3b2024a185611ac22001ab0bcf2f2861584608d8713007a587c9e4884310120f0c1e2961d00b6096c2ee85e72c1f191436586a6ac1b0cec8538332ac171b2c35453b5807a4f229a1c6170e8a17bc35150eb8bba42d62f386a6a14f0f041e18fbb821a0c6a6f9c2ff05d6357a389c11b2b963ea43898df31f063eec7c695b304ba58826f9cfbb1f1a3ea431188ff120e201c44590a71e5242d47d18df31f6a137c1eb83d1006e4da420f8edb087a3e4c78bc67927e937ce7dd8f8d07860f149a182250c2e0cb47c18f871be60f5c1ea84c9083e10d47ce8f931db61bfc0878679012a01142fc802f00963c5a6f9cfbb1f1a1f8c0f583c3078a000401b83e51db613e402d825b078e17a478b94411f26156c7ce841f0a6e37ca85acfa9120e222c8538f2911fe43ac7da8617216943ae4038fbb1f1a188c3f181eb07860f1426c83d707a2000401b936900b60f9476d825b1f0613e42f48f170ed651047c9855b07ee3a9a85ac3c3078a1f043a285e92c15429e01d83d7207b133c27284e11f3a3ed47d186ff2053185c7b2c7c10e891c4e7dd8f8d0c460f0c1e284bf0e26097402d825b1f0617742f38f6511fe241c403888b07ae0f4400080371db63c5c7c9841f1f4640a401d8f28a0530f0c1e2805b04b617a49a1822507820104099802f06363dfc11080931ef619cc41e86f309da3ed27b2c6232b9219143b586cb1f6a1d043514713897e1c4c7b28f7f02c604fca418f289ecb0f0c1b18f829e93136c794468d89ca520a345c6ff021e13aca1e411b9e923eec346811b0d163e347dd961121691a2e08d868b1f5e00f4ad9825d20de4f243b5884310125722345c11b0d161c3c3f687e90dca3e0c3bb86d30ed63972345d61f0d15046e184811a8d1b3d243468fa9207a00f4359871321fe0974875468d9f763d947c69029216a086c01e86b30e26429c12e86f1099a4f244208849108e222c489941f0e425874346883c9ecb585c359871304ba3d947d79105007a43ae2668fe1a9fe4f227b2c71304ba1acc31183c107860f143458f9d0de2133402d825b0bce17a418d8025021a0a547948f7b0076087c335940707ad1c4e1e083c3078a094c12a801f1fc11a2e01e821b0c464f249da88491086222c40483d707aa572432287130d1620f27a4d0eb1eca016cb0b83c107860f1412d85e906360434129825d0d663eecb13960d1f1a429cb078f48ac4f3ebc8828f6b2c1f00f411984cf29fd58361e083c3078a096c2f4831b021a187c129825d0d66583c7ce8f29099e00ec1eb960d1109583e01e960f0465585e7dd83c3078a40a47bf9041007a016c129825d04660974b075127878e33da7b2cfa9225a449c81e803d0d660c9c87f83211eca424c26782b92bed43ae18496170237046c7d450d181260a5278bc5e70c3e4fd421e83e2823700f489383c3078a4d0c11281f103d656cc02d825d04b60abc2f3933f1092222c1ea9415086610dc21090eb22263c5c868803f012a03d49f7802f017a15140df811aac47021c0585617ac46585ab12d609045d588e7dd803d2c2242d4ad9825d20de08cc42188092c431dc4ae45611ac22587e12e95b2ac2300f4b0e82af2c2158761e183c50c3e582ab0dc2352c33212444583d4ac2f3eec3f683c3078a3e347da8faf2b66016c311825d0dca096c36985e90c8a23fc481890d2c2e3e4c21086691bee35e416d869aac2f0884b0a8f7b0cd60a7441e869b0df23e741e183c5086610dc7d18edb09ce151404a84bb082a007c2f3825aac1f188cb07561587820f14b09c685013e0a52b08d33f2c1f210cb06c8090da61912b05c05b04b55826a708644975f56e473b955b175d581eadc8baf2c0b149c73b56038ce6100aaffc84b046556e627c8bb70a36147c5d94fe98bce104a7f0c5e906353f6e2938eae9f8717fc7e14fcf81fe04927e5c5b301a6076a7e3caad06c22aba7e1c6f32ba93a7674e8e3108d62c7a7ddc3c3078a3dde31c806704b53cbe79787710eda44b2797d0690ed241d2770c67927dd2e2e03c8379803a02f21a1c26d2791001e7dd8fdb17163cbc1a18007086a107c7708fcb008a02541bc80bd037a56e21bccfbb1fb6001c21a8ee1085603d47e740079f763f6c5c58f2f0686001c26f95fe800f001c7bb803d0c1e2e2c797834307b22234444884b12264f2411a8fe11f8e0cb47e18fe906d60de438f5601837e51ca7ddcb8b1e5e0d0c7dd84d92bff3fa419695b9ab723f0a7ddcfbb000e3ddcafec03d0c1e57daafdc88b07ad57e6225937aabef53fc11a55f58c460f7aaf1c54527dd3f9602e83f09f7f023433984049717136c5c54dcf90922fb641395f29717001c7bb80391716373c7ed8fbf1092209c5f64fbf9f76001c7bb80392bc53eee0038f7707823f847df8fc71f760a8c1508fe51dc21f1caf8c1c30769373e0038f7700720d0c10d8dcf1fd21834af895f5125d57c66e78fe906f2001c7bb860d171600e44248847104e244caf84dcf800e3ddc01c83430c1e373c42482352beb0bb49e44dcf800e3ddc3078b8b0072209c445812707b2066c2198fc71fca1f0c6e755f382d60492af8c1270e421e746e755e983860f043e283b4abcb03d403c55d58ed2137438f55bf8f3a0ed2adec4372bb955fe1d18cda9fab0f0c1e28d4706ce2dc21a1c0071eee) (ReplayFast.packedGroup 6 0x1e9c15387210d322474461890d094224aca09490f8bde1acc7ce84cd0de22fac49087210f3a243a5f5c6f117d5243e1e087a70f4a20e67c395f11f451a66003821d121e248441c86990e32189436587630cb63ea25f5c4cf1186222c250939b125714d421093ef1f2513d627a832306061acc003821d063a24ac5f58f3d20c23bcc82584e50de204045f793a11fe62464490866b117620f4445849f0c3e189c9cd84f9209e10b421083eb20b6112c82a4beb92560c7427a832506460c0c3598beb1daa3d0c5f786ef1e692fae34487e30f962fac674810109ca00ec5f68ef899d32fbc6748ff70f4e0f1c1598cfa99d3040437884e50076001c1e2829d058233a4af08cba99d30f0c1e28cb697db4e845f6892097d73c2c8448bef0dde401a495c31d064a3c8c84e907517de1bbc80e44f5864a059c49584f51e3a41bc18e909717de1bbc80b44f5860613d45f58ef2997321341234beb863a3be4af386ef1dcd2de63bb876b182d13d6af3870f0d660f043f4949106460c7427a8f35200e3fcc7fb803b16f24e5c13c877720221dac6744b7982021bc427288232716209c45d8889124212849cd871f0e4214d43b5879d1dc240443548ffd0dc2106480144f58e1e001c1e083c516f23cf482584e505320b046608cbb197213d41ce839b199616745f54b79a9221bbc00382c10e1e0f0c3f483c504f21ddc849876b1ace2de46a846ef800e0f1437743038c16059c35983c10786181c495870106360c9419380fd1f3a0c0c794492b800e0f147da9133063a579c84e9075203a1bbe14c892a8607133c01d86010c0e1744003821d07820f0c380831b003e0c947d48edb1f5e3e0cb268f7b2be6208c45d849f094213e429a8ee11f26023440280532b8e3e320b3c60f0d66001c1e083c3060600f40b386ef1e163b5408084cf21c23c8c380831b1de6005c00f826127922124413812521f3058c03c50e18606059c3778ed50d663c2c01e96512c311bbe377800704be136cb0f50c58cd61a6a7f0c03d2ca24f227b5c025002e02fa7acc01d017d2e2e01f8b8a9b9f005c01280bc99870f6442dd3ab0d351bbe11586ef06760f041e187010636005c00f81f103c605c403c46ef8d660c847ac8f71099a001c1e28bef01823cd40e182c1052e13d46604167807a0c0c11586b3000e0f047f0826102ce3d6476a86ef1ee2133437893c91092211c445891307b21c843ce833b076a001c3f181eb078a070c5f785571ebe3cd42b682c1052e330a377c6b31eb2001c13080e9007a0c849e48f4310922114445885b09860f6415583011e6a5854b268f4f08423daa0b3c0071fc2098401e83032c2e08ac9e48849108e209c44589132cb6059c26d86ef000e00f41308dcf27911bbe07e962e82cf4e6c27286b301ea059c376871f0ec61bbc86281632c6e43fa0b3c4e50e1e0f041e1831b2c1a03f487c81670249431607a84e507821fb41e186ef02c601d4092813d01fa4d6c18d85e90cc11bbe07a803f09ca1c3c359822907820f0c1b1806b067643e40b3812501fa040418d90e10bea106401780952189059e27281670ddd43e627286b307820f0c9cb812721c203f4216842b0636441487c85ef0bc256fe3e386aa8ddf0e5c1e0818f0dde56fc39146ef8e1e1acc18483c107860d9c1b68d951b4205d427a855d034620ac437837d2b0a1bbc390565b800e00f413093c91092209c3598f0b2cb3040426795f29fc30c0cb288f3d007a1acc83084cf1fc15866b0c93c88e271844389565184be001ab0cc6f109a204044208849108e22ec4138913093e049428f871ea7431344896c6f1274141a61608cbc8607585c181430185820f1c180492b85820f1c65d4303800e00f418189231096097c9e44303a14e1bb419386b306063c2c7918ef3099a575a181c31f214e17842f785e9021a0c9c35983090452595cb28876321a20c0c495876d1fe524ae495876d209524ae37687210ec6011401e85f50bc217a4003821d12561ea414f884126da0b046af893720d2419482a8661037e02549aa80bc9abf001c1e283c705823f5409f8d5e860700f4003912d2c32427480e8261053e4f24422885b0cb61b2c1e382c1060543461e083c521a1594635983272cae00f4003965104c23f82b2bc4d909864432b28d0a70dda0c24b0c871f0d660c24b0c84cd20c1585e0038263007a594419382331086202400386250c76585ab2ac76b0e3d594635996511eb2130c01e800704c6594ea7f8232aca300f400382630466212444584db07ad593e1e38c90ac9b0f041e2867b21a1592e15d933ea65319ac99456498a6e1012b23c02506354df6059857126f9591631196438dae1912b20c2dd05e63592b1fc6230c892cb637480fb0dae03ac596563d85d61a6ab1dc2eb05fe2dc2b1cc6ff287958de0808124ac3341d41939022823758649e44007800e0f0c1e2811b04ee50eab1ac1bd018558ce6ce83671bd958c62f78294ac5f04041e083c30d660c6c380910cac5b03fc0808f7f0d663e72b15c1bf017958a633c96278c221b84353561f807a3f82389c6e10cb5046e0038713023558461b3836d1999572e13894309ecb179c355471384e656ca08dc11b0c02183c7d4411b800e046c38996111ec9444e62d82e718c13d96b0f803d2792212444583c3078a016c12d85dd0bd2572c1eb84bf09b2)))) (q (q (ReplayFast.packedGroup 6 0x1aaa6ddc67b0d4d36de07596229b4f065c9c782349b4319e42094d9b8d0a10526ccd4e1267d021604281da9b2f022421480b0886310c45944d958b3e06042d44d5f8b3e16a46a8c1810ab531f6044866918f9352e42389132ba933ae33582a9050533a6427933e98fb10a42014c198d1e38fa608c8290249303e21b83d497db1cfc3e54beb813a027c1c94b878ebe55925bfc5df0bba112c1f78b7b803a104a5b7d40b07b12bde12f933e909f213c4214aad8a8a513a430c03d2af90986130830110c2183c7f048618c1e00f441cc4bf29fd0986430830102ce001c0f881e3078609847768ed51de60cfc0b884db02d62dfa2edc4211e39098613084d304c2136c7af95e909b23dc2130c26117de3fbc7f9800707860f1419f8d4b1b420b6c6694261866e20e41308f39000e2ab419f8f3c84c3183c01e80070782176c13080ff155a0cfc83787c3076a063c0e1812720ca4e2c20f888907b12ab61e083c3078a36646a5827f19a50986307803d000e0f0482087c3076a070c811903904c2107c2df93c88bb7183c01e82a30bb524761ec888d109608d241cc8390c1e00f48168f4f01fe247486b82a3046a2124413888b024e04941ec818f02c610b485f80f517152476307803d000e0f043e183b5031e2ab482a4839923a20e4820800707860f141608d4b067e41ba556c12704c2573241cc7c3107121b6082886c9257183c491c03d0469247615195fc921f00f4afb486d8df21282430c167066120e630b87138cf21aaa2edc235084216fe424888b07b113d66ed8ddd0aca30621b8c5d107ad0c0e1d48cea8603059c1808f82811710cca0f404d843a022c026801086033b6c18085bf060612fc7bf8007067e0f041e18f8706620ccc1b88f9d079e043c37f84bb0bb613d47bd45db808a001c3f181eb0786089cb0a80930ab200bc0df8265078e05140368c7c86e3001c19f86f9020a0c2c430886d04ca0f1c1b845bf8bb60cb47a443039e9216fc7bf8007067e176c18184c31f391a662ef85ef0e890c0e25f83030dfe043c25d8faf037e15147c9832d08423e1c1e083c3181e367c1cd8d968b7f1d8c25f85bf207a3ca22dfcf7f0b7e176e26c8fb48b7f59347bd8007067e0f041e1832d1f0e13d61ba83c71b290c0e2698fa286033dfc003833f1db61f8c0f583010ba2181c3058faf1f6a0c0c2df86991e52176c27a8f9d09da04147d1855706163b844318f93118614dc250469981fe00ec0929411061516feb268f7b000e0cfc1e083c302c60db47ea8d9504fe3332181d64d1ef60f0418183751f0e1f0c1da832d031e3ca407f803b29190c0e1e083c31b361cec6cc43019efe001c19f8edb07820f0c1808f290606058c2df8da11b320db46dd8699065a1cd47c3839d1b791a667bf8007067e01147da83330de61c7c0de8919028a217c07e830a8b7f3dfc1808f290606001c19f87e90e263ed434c8f9d0ef21db42df83c31b4e0f146a88edb1f3203d41738afa8d331bcc003833f020a1a62389c007067e078c1e184eb09da3e742e386f9020a0c2c43188c3093e14746d843039e52001c19f8edb07861fa418181051f3a176c7da87131f3203d441c87790eda04fc5c3483987860f1441c47138bb6243c2dfc4651f6a078c1e187e909d23e8c2e487790eda16fc6e143039e52001c19f83030e263ed448e84f48e27001c19f8712923b13ac2768f9d1f461be4215830b28b20f42487c3c30fd213d47da87790eda36ea181cf29000e0cfc76d83c3078a3e6407a83031073352c57b82e71b410c0e09f83028ecf57ec43144f587820f0c27a47138de61a66185885f1232575a2edc3c1078613ac27acda116fe366419681371f0e0e6c60843019efe3b6c1808007067e04740f881e302d605c4181c3c3078a2dec5b782e715590c0607a8f7f007603fc003833f04ca0c040c7812717de208c7bd884d10be0b0412285d506150c067cc8f7f000e0cfc3f683c306023ebc373842d0daa36da180cf7f023a001c19f83c107860f14b268f7b0582352c19883370e820ed20b3c16709ea3b6c1808fb506423e0c7c38bef0dde3dea180c16709ea3b6c1808bef1ef50c060b386b309ea3e7437883031db6133418090a71e520f041e1831b002e03f4012803b005a08a42ed87131f5e3b8429a84a1118a20a434c471382ce1acc27a8f9d0de20c0c76d84cd0602429c79483c107860c6c00b80fd004a243c390879d27424ccc41c45db9f3a1334378890f0e3e1d8c13e8007043a1f8c3f68f930ce61d9c44485db123a4e6c30f86250d0e10647d487131f311d9e01d938b11821d9c092491d800e087444485db2736187c31284210bf23ea43088fae921f00ec2668921104e1a66093818f01850c063598f9d099a1bc42f785e121a23dec34c8faf0602247439089191176128429a93ef1f2602343398537121e3e8c35587c705323e1a48ec5ef0bc21e7435543018d323ebc359800f2c5a3ca418f8f831f0e17bc8688f7b1f3a133437882990602357c38f43019246217448c804521a23dec00387e303d6243c3398f93012a3b842ab81bf017a03a41328300921f4db48688f7b121e001a34cc5ef21a23dec3598f9d099a1bc4003866b0d32003cb168f29063e3e1c3d382a70e4224649b6890f85820a0234cc5ef21a23dec33585e10bd21acc7ce84cd0de2243c794831f1f0e) (q (ReplayFast.packedGroup 6 0x1f2c01d904f1faa507c7369103111a12644148120978316dc2da85a10b3e138c3038b8321aa19a43448089006e0ad45e05089a206418427d90b31ecb16e42dd8f7e89c73d9427184bf1706435483085b90b6e42247b4803b21fe0f3ca0284e7207e445c07f841f26c543fe2dc85bb2715422686884e29ecb138c59f813f2262182c27184bf0b7216dc7b48f65079e5014a41903e9ecb13cc2714ead8bba3d92271c5b90b6e3ab488183cf280a3ff425b94471faa40fc7b480fd0dda44c4844911709c6182ca2850898b6a16dc272859f0b421e740c7860b0e4252044924ead9d5a3c6c2da85b7211244c437890ff222e167c2d0879d031e06fc30584cd1ed200ec5a08128a1ff42248988b8321aa418429b84cb21fd42268958b8321aa16dc80191170a6e130471d50038b6a16dc8014eada2562e0c86a85b71d5a422488b842728223f548818537099239b2a08c037170643548449117084e16e42db84bf2822440c1e7940509d640fc7b480ff033244cc0905411967e422409f849309e14e2e88184fb1efe42ca844d0bf1ed200cc84487c1177212fc273910302024d8e0929133a716438644483d2a17f1f042da85b709da167a756d12b22623ab488b90bf21c244ca994c42307b144ce7fe91030de22e0c86a8b3f0b6a16dc21180370c1613341ec888912261c843ce9105826e168a87fc5b50b6e3a943f387750a363a9a870d0bf21a304fc59f50bfa26216e42db8f690066422427290bf079e501481f80ff17c64e6a85fc4f30146429e2da81e503da16dc2d08f87038942265c1842321a93ab659f8ead2112440c84ec13f1ff942262ae849309de2e0c86a913109be1f846e14f39855a3eb2756cb3f03e607940b84923a992248a5c1cb831c0f30448814d8385524ca2608c5b90b6e16ec208840f004a17bc25e4be3982222325efce071d5a0ba46c14bd986521f3a5eac5b50b6e16925e0c79d2256063c5ea94ee977316d42db859e976316dc2dd809f0d0a105a5c9c7c50b452e3615282a1212a0ca47d64b83a0c213ec5c190b2968b16d42db8b438f3a169259fcb930f3a2cfc83085b50b6e167c2d284bf031e2d0c5c684ed09ce3da4881803b110204048444b438b6e2cfc2da8b930f3a167c8308bd51f2643545a1873b0b6a16dc5d683f716892eb62da85bb17812d0e83085b50fce16ec5a14b93972644ac5e78bad172641843f085b517722ec43e587332b712ec659f8bb920c21f145c64bad97262cfc83087e10b6a16dc2d0859f17aa2ec45d684952206511c37f8bd787661f2a5ead12b179f416c21090d4976b119c2368bb4977f2eac2388bbe978f033c06888049787244c38c4b938b6e16ec7c990d517262f645e183f717712e4e7c990d5167e1f0483085b50fce16ec5c98b438eea2d0c1fb8bc1977a146c5e04b438b6a16dc5ea90610fce1dd45a14b93a0c22e362da87e70eea56e25c4c5b90b6e3e8a5c1c5b90b6e16ec1f583ed0bce007420b4b81886a0f625a2cbd51687146c5eb4b41a9021c8259fd11716822e043f087cd07662d142db8b3f168615ec5d84b3f8aca158459f4b458b6a16dc5a28bd50ade2eca5c0d1170b6a2e045c18bdf0ada2eca5c1c5630ac22ee25c0d1170b6a16dc5ea8bd90af22ec25a0d1170b6a16dc5c08b411e722e0c5ea857d17b12e0e2b2857117bd2d062da85b70e821cb4a23910309822f1c5e4856516812e0683691170fc207cc0f281ed0fce16dc5c09095039607240a183271ffa0d5c1c8910317061f3c77090d5098214dc5e34b838b6e2e0c5c98b8d073a2f625c0c1f30b6a1f9c2db83b306420d5c5c18bd517022e4c5ec83610aea2f5c39d8bc6970716d42db8b8917be2e545c1856906c22f2439d8bdc9713158c2af8b9b17122f3c1b0873b17c540f682d90d49d2b16e42db85b51d5e16ec74a8e7727fa40f2849c3f71cd54226a0d8120a0df14ac464c8c91109418683085b91c41418683085bb0b7238b2830d05b21aa16e42db83f71c89416e2db85bb27fa3e4c78d84372255413e27284cf22623f54881503d87ee435280bd4cf0f5d40463b185b50b72149cab34f5f9e3640447af4f9d8582091a7afd01720aa40f47ce8f1b0c023d7c483888b209e0f5a82ac4bf09863ff47874f9d9e360cbc7ce504f807a0cbc76f503da02e3c6c3008f2709b21da48279489007a40f476f504f8b7216dc37686f11e1e410608784bca07b18041918ef71de209c43798f5f0e3e40b64898904a02f3c6c76c803b0c02136c1eb8885101240447af82711ded40463b88ef6a00f16e42db80fd020203fc7878ef10e1612f2801c7c10b3d3ff62dc85b71f693f8625f84e5099e3c9c7878fd58dfe511a7dac10f096d3ebe7878ef11f470f3ca024f9d84da3b7a7cccf0128f63b927c9c5b70b763e3633c840e9f0f16d42db87c70b3d3dfe02e83ec9ebf18042dc85bb2b923c04a3d93631dc9344668c8d130ac634427a7c5cd07ad330e334860719851bde37b878306193d26112822304f53d0e03394a49e7b0ebca1f4f399686558c5a24f35aa1e1912794c6011e471dc413486469e3b17fcaea4f0b86e60a4a779c053048d3bb604484272c913b6e15d892e9b4f18b41f74835856e369a02ac0551069230e46188629dab127c00583e49b87124c2ae8dc29bbb0adc11a4ddb8f1a154a6e1c5530a6e109c7364dbd8cf6) (ReplayFast.packedGroup 6 0x17fc24c84bf006e2f3c87e83cf280a40ec379876929112f3e0ce93cf093116fe07486cb091d126601b91231ffa43f437881650bfe433c04484e3099a108c2dc85b70b7639ac7368e6107b212641fe8bd51105138e10d82211f4e0c8c81d44978b7216ec31286231fbe51ec857419d82ca06742718bcf0b7e125a5f1c04b0b7216ec1f64bd5911e2f542014497884600dc0b286011faa43f404485b90b6e16ec37b8e6b1cda398452c83d9092e12641fe888317ab201441e804b07ba2f5237bcfd5098643f22dfcbcf0fc218045f184d3084e3f5405186f70b7e44225f1c4c91b852f3e7ea80a32192433c21a84c9179e436c2dfc5b503ca07b42db8e6d1cde158c2b28e730b7e30ea5e7cfd52192433c2648435179e343a2dfc7c30395138e7ea80a303ca07b42db8f631ea6071c7ae853709c6130462644e39ea63d8c7ea8f5d0a6e109c3f08dc30b6a16dc2bb8e7c833b028c0b281e503da138c7b18f53038e2f8c21384bf033a3cb430180350b7e39d20cec73b06563d1c7a0819d0ee22fea73ac603006a08d25f1c4e317c5381e137823297c72f8c1588f4697c70cac1568f2c978314dc4364b8d9012190237bc439006e0f64441888d110e223c40e890d1781138e0b284bf09d6138c37b8087043e2e3487e90cf0ce6180401b842307b2220c44688bb064e40ec08286f9093e004441e84fb00962f5630f940d215d2e360b284bf09d6138c37b8087043e2e348648601006e10d41ec8883111a22ec5ea85d717c60c9c8184be389d6432425f85b90b76041424f801109f6012c1f690a097ab22ec043821f064e40c408286f9093e004441e84fb0096187ca0690a0971b19cc2138601006e0f64441888d111e212c776832f11de3e8237bd0012016403c30080370a6e4ca444188bb10da0c9c7f844e389d612fc2718b8d02ca2f5437b832f1f4d1bde49e82bb0ded2f5649e8887121a223440e8883111e10dc01b81650bfa2f045e7832f1f2e09b4ad44bcf85760cbc7cb4bc1811219a4776840517820aec1978fa0978302249be4b8d82ca436c88e9109084614dc300803707b2220c45d886d064e4112271c4eb097e0594271832f1f4e3e847cb8601006e2e04491c537110622ec43683271f01138e0b284bf09d6138c01a86032bed1bde301892289c700d430182b709c6424484590850a6e2e0444188bb10da0c9c81344e38c2e11063e18dbc82cb1bdc2208f1b02ca138c7b4832f1e71138e83684e282cb05947d6860f08823c6c01b8bc1097e57da0b2c4e3171a4e2c0b284411e3600dc5e084bf0dee138c27584ed2206445c81e83d31106223444488bb103a23840598589001e147424e4b8d8dee2e341978f68971b110478d86f7032e0cac84a416597821bdc2718165222e13b49c54a5f901a0f4a0b2c4411e3600dc5e084bf02ca108c1e9888d10521bdc2dc85b70a6e440c1e7940509d640fc7b480ff2b9d059686a8e0708823c6c86a8bb1202a021c10f8037178212fc37b84e31d9e16ac52f911709da3da40b4816502023e4c8958437283e220c4468805103a021c01b82a910a602cc05881790f0e24c4064938894bf110478d8037178212fc81e83d3111a20a440e8a5f1ed240f42208f1b1762405404380370dee2e34059819d065a425252fc4411e3600dc5e084bf03324e5229cc5b70b764ff2220c5b50b6e16ec9fe90d5088210645c190ee88832f0484e9117179e2f5474a85bb0b6e4ff486a859d0dee13b47b4803b09ce440c25f84e31d9e16e42d58be31cea39ec52f8e63110614e42204bd59782427488b86f709ce43fa5e7d09d222e2f0437b84e302c616d4868912b17aa1ccc5e795b910e52f5684e8bd5222d43462da85b70f82169284ed03d17c622344259411213a3eb401e90d0a823138c9c5cf6920db05ac83651318bae1012868c60f17821bdc271816303e61f9c193873b279241b41ab825d06c5427619786f697c72f0425f86f707a622045f1503d883e40f2844d05b0b6a16e4751851d1d55416e2da85b91fb7149cab54bc18dee3f5488184c317812f8e01e8f69065e3eb2478c0530c4e0f8a220c7810fea147410388bb0202059424f8bc70dea208447888fd0882560a5e0c4e30b6a16e45dbce390a3a38f237bc6f720b6435420c90ef0b7616d42118f1b170703d4245487382c616d42dc8b829017230440546f78dee21ca5c1d55b1ced1bde27185b50b721bda439c4e302c616d42dc87e70eea2eda37bc51f2c09013637988290c16249407f87210e3e07ec0bb86f7061a0c2c2b8853f0746052446a88db10d221cc4109571009a535259fc5b50b7216dc28f8fda89c72e0c86a84e30cd210845e09117167e440c29b84c920c22f8c89886f10942003c00284051136507a5f1cb3f22062f0488b8b8321aa14dc26484e320c221b481f8be3064e3da2830c4210cd222fc460889f11121014001941e97c72f0488b8b3f220613245c190d509c6108401d810117c52cfe5e0911709c62e0c86a84210b7216dc1e79405207e2cfc7b4803b09c203fc5f1cbe3283d2cfe84e8b3e9f9f177c1494bc1a1a23da4844803b20c222344148bc1097e16e42db83cf280a3f3c81f50d1a1a22f02859c05d281941865e084bf09c6181c5c190d5209f10841e84bc189c62e0c86a84210d1241843f085b50b6e167c2d0818f17823c6c0df81c31ed2))) (q (ReplayFast.packedGroup 6 0x21c2fe85b50b6e134c9d683d51106223445d881d064e02cc7c085710afa21b475284eb1f4118f65d88f7d0c4319ac15480870bfa00dc21b890a8777059405783fb10322f0c74b8bb107761884261900a8c432ec419790210bfa00dc21b83d51112244c5d885b50b6e1da438c87a70f3a3fe40e085a4877705941fd85fd006e10dc057881907aa221c486888d103a220c9b68bc30aba16ac3f385b7043e021c154866b065e18f467580b1275a576434d883d0eea0eec1b98dd902ea0e8c0fe86cd0d9e18840d0883311f92f0e74b85d717861bc437c832f064641225e1c5fd006e10dc5d8900b010e0aa4485d3ad0f3a3da241cc66b0552021c21b80371e3520660b28bb11822206401b900f087217f426983d51112244c41c890b065e4082485c7a50e3120e63768dc320160cbc3788838903305945d888190dda370c767832f107320e48914819982205942fe87e7065e1dd440c8bc3092d2066335821f103220f4891888309b224f240cc437006e19ac154821f11e620f44858819110657642c1893c9d9f19ac10f85fd1b06125c87e84cd0de2501c49e4c1182ca1da46084d8389be360c9d5893c982330441979122982305945d8832f107118f6335821f0bfa0f544418887107a243431e869a907310e42fe9021006e0f54154866b110e2434aee43fb82ca18040b280af1ede02d47d98c1122122ec480d88390b6e16ec2078667006e0fec44183d7099a24421fdc21f07f5216e378871e907316e42dd86250c463b3a1fdc83d0df21bc48228327226d067615d82a1203502d60578f93015e1fac3728165098a211448682ad0c0616d42db85bb081e199c24487eb0dca028c0b281f70b6a07942dd80fb267656f487940af82ca16d42db819d015e02d4301803507f60ab42628849103620e442d90db0b4202240c784230165216e0b28603006a0ab42628eed085219a40448f39097e3d5a1fdc165098a211c48988491116216c01a86031d2e16d42db90bf0b3e1e7421390c921be1bc4a5043f987f60fe468f485b82ca12fc01a860307ae223442584c5806a180c156826d267d02d601b819d015e3a5c0b2885b016a3e2c88486f1098a1da42ff94889fcf0ca484d4f8b816a1c3c0ce80af1d2e16d42db8fe7207a0ac47c581c10f8e169281ec7e103da1f9c02483290c32031419183910e1a40f4158829b1ff140f63f581f70cf60a3c99a824f05a9405624490c2a00310fc4784fe7816a1c3c05781650fce3f9c2118f970652421482c8777078e1dac67c4fe782ca02d438787e70ed21dd468b40b5815e06743f580b50dca42fc86f8fad1fce108c67783c720f13da62da85b70b3e169425f818f07b2544405940b5833a02bc42d8f691fce02d485f90de9fcf0ac47d68b93065e3e2a7d6cfb9091f0ca484f40b5884602240b28601217e02d487b83d501d6544a05ac1650c0202242da85bb016a123c25f80e92a260f6205ac1650c02109c446881d01693da67d98911865e44da42dc0af033a05943f586890dca216c48884bf09da437c21486d3056a330a488ce971ed21b4c4884f699f420cbc88849118b7216dc15a8d2f1a6a125469c485b8fd61a243728165033a02bc74b885b056a244486486d3099a34ba488c1650bfa19a42148f69103a2444aee4f69885202242da85b70166063c2d04f1b8b6a16dc4468887103a3c6a42dc165097e3da415a885a9ed317f42e986d3127a2e363b48b8d1109216e25f81650bfa1b4c21b885b12793d5e424888b26513ce62da85b71092211440d8f1b921a02cc34e85a3831e1e742d14eed9d2e4324424888b098624f205ac5b50b6e16ec2d0848f031e03a405a4ed586521f2a767d0b928f63f9a5c9c1c10b6a16dc2768b929d4f44443b590629d3719ec1494e9789d23ff274ac67310793a1e3128623165b3de4a3d8f90884f108c1ea40af833a3d4c21380af1eae10fc7ab80a302ca1fac0fb81e50b762cb273ac221107a1be43798f5d09ce3dd22dfc31d06563cec7ba822129bd02be01b81650c02108c1ea8887121a223440e8089014616d42db85bb1cea16842cf90a7031e1e747b780af0cd216fc34b4e7582ca108c04485b91cea1da47ba84e71eba13ec7104e75806e059430083d5110a2024446881d1cd616d42dd94310c821b2c24780e905e202c224cc6d30d2d109e7b28f4c833b028c0f281ed033a12647b18f53038e109a735c5b90b7618943118f3328f63d32213c4271eea05942da87e70eea1da47358c43988615947434e6b8b6e3a02625c7691895394e2da85b90b6e394c72c8e4b1c82557c2b28139186922be4578448975b175c2e98ed489331f9c0ce877509320594735876917862eb2735c1651cd618943118bce9cd705943f38775175a312e3b8907897ab016c03e4bc3806e18042da85b70baa18943118bcf17aa137c2778b811d4e3aac444856317852f5601b8ffd097e52145c04bcf8b7216ec7f6947b21792eb621a80370c0216e42db8bcf21be134c5c08883111e2f5473583cf280a3ff48248221107a3a042da85b90b760ff474d8e970aca14746258139175939ae2db84ef222214dc7534dc38b7216dc8204bd58b7216dc2eb86ed1dda41048884bcf806e18042da85b709be2e044448913179e13bc7538eab0ac61c8a5e7c4df0c0216e42db810f097a1bb438f4499833a05942dc85b72246) (q (ReplayFast.packedGroup 6 0x18ec387876b0eee0cdc199811d015e206404981bd2a7a03d485286e90dae3a2a5ccc60304da190c5bcd4e1279129ae9bb825a90a716e42dd8852924716e42dd8ecb28f63b1a48dd5c1279121963b485cd0baa2192485c039024923ce39985a4907f06fc2d046cd8c461894479883b0986189431188330c7620fc1dd86cd04de173447ec03d2ca523ce31d883f07761b3419c86250c4620cc3b885cd0baa13047fe8bcf097e219601e9488907f189431188330ee21f9c31d877b03e616e40f285b70b7604740b58171132620fc08080ff10765014429d02b28f63f0241fc1f303ca04740b886230c4a20cc0b587e70c761dec3b885b517ba16e45e985150b9a514241dc5b90b763f64a3d90aa907309bc9e448338b7216ec829947b1f8920662dc85bb1f311eae16a95408d9f17bc2f086aa8d9b16e42dd8e8689c70ce41dd80af02ca16dc26084e31f423b7c77090bf1f2e3e9c300841f0992248c1e8463d81260a42271c34302ca180c19c84c1015e16dc01e8f5f27923b84424888b07aa0f5c85f84c321fa107c86444c189d63ff21a1c26d02c90ce61dd80af02ca3b6479684c11ede0ce4301803d06862214404888d1096185c31e88ef1e6d0d0e2db8ee11ea60f541eb841f097e400c7b143399eea02bc76c84c11ede05941dd8f2d0c0600f419c85e109c60d0c1eb44e3897e1334a238f5c86733cb401e8f7509c616dc7708f530c0616e436683d507ae107c25f84cd1ec63d747c383cf280a0ce2366c5b71dc23d4c301821b1cd6220c442883d101219cc31e8f368c87180c13696428c7b180c735867b04da583a1a1c88d10960d0a29bc5b70b76025420b44c187763cb40578ed902ca16dc2dd84c127fa3d4a260c603007a10841ea888d109609b4157933e877712640b283bb091e130429b8f6f0c0216fc7ae8e6b0b6e16ec9fe8f530cd2186c1928f3b1e82088437c81051076219418593ff067e09cc79945378c0216fc7ae861b1cd652443e0832504ba1aa43558f3b0d96199c11086f9107e1912271c5b90b6e1bc43798f5d1f463cea260c1650932123c1dd87e70eee3dd47a0876b0b6e16ec9fe8f5309823dbc2108e2889833dd47a0876b0bfe39ac02385b50b6e524412e84c103860cd45c48f5d0de2138c2cf86a9097e1b2c38f902d0c85138e2ff8e6b0f3a1c6cb0e891a89831f842da81ed0b6e169406187c701263d1c1c98c168933123c02383bb045605942da81ed0fce16dc74b81bf09323e4c19490d1064616842d280c30c021ddc79e84bf0f3a00740498c4b182e3eb48458ff9210a1bc4391821f0ce6246441e861f0c46503483f44998776123c0df87e10b6a16dc2d085a509da3b5224bc7eb0b6a16ec3728488891f02bc7af44398ed21c621fdc80727b10eee3f083bb07f62f641fd83bb08720cbc24b913722461eac2474497892e1e943d48fe6892f44743d38329212110e61fd83bb0fd61b940b287e7065e1ddc21c86d3226e41cc3b58d4505ea386a21cc4970b6a16dc75c84391d7d125e88e912320ce1b4c3b58ec28873158473f43fb877602bc0b287e10b7216dc2dd8ed91cd63dbc7b185fd07f63dd43e487a527fa3d4c334842514d629b474185371eba501479d86f311e6243424c43fb877602bc76c8f631ede16ec2db93fd1ea610943f085b503ca07b419581c91e8e1f3c3d58d111bf60e9462243bb815e05943f081e503da16dc24b8ed91ec6011c7708f5307f60c941958f3b072207247a38f4101860eec0498f5d1e6e14dc1ba829919c50fee05784970b6e3b647708f53292209740238f6302ca39ac30c87e71eea17fc1fd831d1e763d043bb82210de61dac21c83b30d5218f435544398ed617fc73585b501862e6462b8093268e3cdc74a891887f702bc24b8f751db2011c7b187e103ca07b40e48f470186024c79b839308720fec79d44978fc20ca424b84c1065e1f34271832902ca1f9c7c9908521be1ea43bb90590ed63a3a271c7e70eee0ca43f087cd0982125c30c822b02ca16d42db86ab1a2217bc33d8dc309c63eb414c902089c716dc26f84e30ed63a9c82685370f523a0a271c5b50b6e3a0462181431ce1130624b832902ca1f840f687e721220cbc19187cd22460e443bb90670ed6374c68b83a11d1d125e194861902ca1f842608f15092e138ca48832f064609743e691232076419c35486ab0bfe1bcc3b5863d8d96199c41f86428983107c26044f582860302260cf93065205943f085b50fce16dc8679085065e1f3486f877720b21ea43b58ec10ac23aea21ccf7502ca1f840f281ed0fce0c740e48f4707262de47a043fb8fc216d40f281ed0b6e0e5c3d4837503921f3427a43bb9faa1cec3b88c16815f02bc7c983bb07f602bc0b287e10fce13047ba87750ed218f47b187c908721e94747463d9eea2ec479b866b1cd617f41e6863d097e16e42db84f3127a50144418e751e7518f65d88f370bfa00dc41c862189b20f5a260c0af077605941fd84c11762188479b45bf89ce3f52260c0b507763cb41fd80af17623cdc33581651cd617f41e685b90b6e13047ae94051faa3cec25f893d10a6220c1ba85be89830eec7b184c107f610e405a83bb1e5a02bc5d88f370cd60aa40b28e6b0bfa00dc49e93ad11061eac2dfc5bf1e8d0eee1fd80b5015e2ec40b283bb1efa18f47d38d831f7200dc21c866b0552) (ReplayFast.packedGroup 6 0x87c49b492f843624ba46cc80311b1126608e84989ccf13acadd4e5381b64f7a70dc5b726b901460288fe29bf700f41ea4dd985560a5c94f4dd383ba07a407d4dc385560a5c94d49b993720b6c17089b4937326e416c89c29b071b4c6354d4b810e19ac1404d118c160f5a675c545082920e6300803d1071338e3af952898af18a431587ee9823164c6084c438e960d1a60bc093011e4dda608c4a517b12f76012801701ee06ec05e4bd98302155a5e9c7e50fbe1c34a2e4bcf8cea18442fc4bc38c620fba5d6c06103f12e6617b82ff19d92cb63128246953b16ec06d81f8930f08941e58639047926164c289870bf12a363b19568947f1d8cb03493f91be22fa491ca8d0a3a2a72490c5ad0b623aca48ed34b17ba4d2c28c8eb292171a1404f85950829239e35f85f890e71f7c9b84853807a247241dc093052520ce3ef87c89033085449f95870b6e54823c2c219090e03ea3b7c39103ce0d4a37ac73b0ef914be0bb852e8ccb08040d0452f8402068a271c1ff29b5106e20d84c1887e399a24bd0df176240820b4c6f30615003631d800d06721304271816887fb22ec24f43e589f657120b4c0550fce18ec3bd863b092e1fac2da85b90b7618ec37181690ee2392c72c866509f643920b4c7eb0c761b8c2dc906320e6417c27d86d11c91003630084db00760f5c446884b001a05a45c4832507ca04047d0823304de418a1f2c4db0c0251420b4c00d09b61804a2880fd02d2040407f903682d316e42db86ff09790036028805b09b60154300803b07ae221440485b90b6e003437f84bd002e058c808807d04ba5722006c05502d6003427d9062801b14bc028805b09b601542da85b91c8e0474300803b07ae221440481691106201c36683df07ca013c37a84f1001a058c2dc85b70a4e5724320825d0d6211b43ff85c111ca239c453891f089201f4722803f0e1e16d42dc81e503da16dc1fe83f7107a1e1443987331cf61694a12839703891bd630086cd0b6a16e42db905b1d3e3a84320846d0ffe1ac42e088e5114e424c224452f89b604743f3863b0aba13c43bd9088898f00e49c793c888870a8c775412184e601ea028c0550d9a1f9c31d8601107601441dd83391ef2086c0908fd91ffa3a5c27584bf1fbe1dd42638e52824313ec26183d71106201c45d8bad107a1bc437c8fed064e3f02028c63b1076180402a8ec70d9a16d42dc85ab0b76136c1eb8883111a22244428807117620a448988cb101220647ef890b10663f6427d849f093a28fc7168e4707ca1bd43c28bc700a2214c090852f0ede05dc10081db102223e447284430b8120ce2dc85b7079e50142df8832921716e42db810101fe3f647d18fc090a7015436685b50b7216ec31d90110c821b2c4298e2d1c8e11b42448fd290a716d43f384fb28523f642df8774903316d42dc85b71032391472385611c4120662ae863b1076015430084db07ae2224489811d0b6a16e42db84fb1fb20f3ca0288191f8213dc07f94510e7650a241dc03b007a0eec7bc483580020f5a40cc5b90b6e18ec1e794051ffa3f547e08819067120ce7e088199f863fb2263c7691fd90d061ab8362845f16e42dd8b2c81930ec43e640b5a71a242a02acf65016a41fc0648f910682429411780550bce17742db85bb0c76131c07480f5103202bc1568033098a212440d84970f86103c6de90a11ff6108cb114827ac463fea263cf65068242941fcc5b50b76122a05acf6501923e441a090a50b6a16ec05a8b83103103267b280c886833d947e487eb0c76119437486d7068241fc1fc8f9104e620cc138964e87f33d941a0907f0dae1b34301826d055658921a0cf65045e0cac7c886cd0c760cb419c8039173102d611780550bd218ec30180b5068200e441a84bf1faa131c41d43418b7216dc07e8101097a20ea117c0550bd62f3c1a08f65045d0d062dc85b70de21bcc41d940510a508be0648f9104363f2402d8bcf0bfe01542f685eb0bce1b3431d822f068202bc19c8819008214dc850883d0ce63fec049802f01fa04345ec8852868303247c88bcf007217fc1368d4b279108be42085ff04da4ed2064cfc900aa177413980b38086031202ac63b21663f2402d805510a62e2441d883301663e441dd827300860c945e7876b0de20404300803b099e1c7c490807d104e4ec2059c05510a620cc137860304362e2441d90b30d9a18ec1a08ffb0166206429c90a10ce6032419c8327179e1bc441e831f108241fc14f822e81670154429883304de180c5c4883b0c7602d401a80b286830154429883304de180c5c4883b216618ec06480af0672206401e93c91092222c1a084c307b10d065d890a10832107c85290af037e065601f809327a5032602a8853171220ec419803904de180c059d3c91092209cb2c4055a1663f2402d89230d9a1fac0fb81f30b561f9c2db85bb04420c24419835704b2096c12e82731f224ddc3018bb121422f0c5e78bd301fe00e49e488411092217c413881b182220ec37c883d06160c345ec834110320ab4044880507f202cc0588175032a032402a4bd981262f62608cfd5097e57ca5ecc85f044220f418686671e152f4e7e482731f22180c12e830904421b3431d80af06722064260883b0df20cb404987e103da41fc1c882ab045e210441e866705252f0e7e4827310661fac2da87e70b76))))) (q (q (q (ReplayFast.packedGroup 6 0x404481094bb1ffa0d941b08c609e373c6c8c4501b8fca1ddc5f587df0fd6406c81094bb1ffa03d476192eb250e0cfc95f502196920bec5ae501ba02203d4975501186da0dbc6304ffd999a0bec62e4ffb83de4d7c7fcc093059d06e60f081b901020b3a7f3cb5d05fe2aa27f1cfe305d20bec62d4fe398c20b9465d4fd598be3202775c36b19ed339e56c82ff19e13206640861b0c2a1f943bb92fd1a8133662cb87c89903185430d87e50eee3202665cced05d232f2640c6150c3608e497e8beb99f20bec6364b5584721e8a3edccf905fe2b8a3d0c7a105d60ba456947a199760bfc567476f8386030236cccfb05fe2b92166c3f726490b2e3f287748477178c2ef87df04760b3436c82b3053a1dbc79992532472488c30980930f960a4416587db0f420acc14e92230bbe3ccc04982910592486c1328bea8fb70acc36a82f505ee1a443ed924c8edf0a7415982b50bbe1f7c3f2861b0c2a1f2c3bb92d3232e4a7c41d809305220b24941826516aa332c11c8ce706c23204187876e999708e46484b5585660ad48cb86d505ea0bdc348930b0fb703d458946d984760b343ef87db0db233dc5aa83c72486184c3e58eeb248d2d5667b87df24a648e430987cb24ae350c5aa8c6b0cae35041b6871716d234bc649c13f06752d5691c8cf70fca0dac3bc8d408db3177c3ef8b550db2184c3e58c9319f60ba41e38ccb0d8e346421b8421229e4fd491e4c938c261a3c3d38fd5248d1b665aa87df24860f1c36c8bed19f51b6692183c70db12d563ef87e524a648e430987cb19262d5467d865705d23514665836106da33645b6824b29611f6e3ef87e50c3618543e587770fb633dc6a18d411fc60f1c3d392fa9fc71854969836b047231aa7eac3c719dd1f6e3ed823916a91f6e34782390fb53f4e226937a9e3710dc3ed4c6f98de2b5a76dc4210866498265ad407273532ce02e8da6992b0bcc1778c9099271a3c67e4c6f85fe33ba5aacc6f05f633ea48ac42d1a291e8e3d18ad305f62b023edccef05f631923d1c2fd05fe31823b2c17f07211b663478cee859b08ec2f185df16aa32cc36c926f248a0f1c16686570eca0a64799922b01260a4416587a1807e1fb43f5833b066604349aa802f00b24eba3b2d24524e61db467c42cd84762d5465986d9248a0f1c93987df0f96178c2ef82cd05323ccc915809310763b6c148921f0d8e0b2c132891519210b369229273078e1f7c3e587eb0fca33dc67d8c610f520cec19982e504ca49b465d921f1d860c3c1a68cdb07462fc40db81ab05991b6630a823925f20f1c3f287772662449489487df0f96177c3578cb505620a648dd92ab01263b6c148928b0d8e09946458c95192632443d187a10eca32243ed84690db132d697c83c70fca1ddc97e8cf89967184c30d926e991b03641674915853248ac79980930fda1f7c3f582f505ee0bc478d817f19124dec5628c9519160e4493180b904221ea41fb81f924da3234356855b0b2612e2475c8eb0db3245436c4b55a62a185492a423b8bbe18ec11d86d318be0acc14e8b550c363ccc91c9223012609c414882c904f62faa5aac23b18be0a7415986d30c76177c3ef87e50f961ddc5aa8f3324ae48e491180930ed609c41488cb3059209ea5aac2390c761f943bb829d05661b4c65a8271192232cc1b0836d0ed632045aa92a302a63b6c1ac4cb5853a0acc36992911db649e41338cb49e730b9c6634c85a4ae1dac91c4c5f8da6342211dc63b0bbe317c11d861b24aa3ccc922829904e20f1c915809305220b2413d8c910dae0bdc93480f5158908ee62f863b0fca1ddc11d9255248a49cc14c8271078e1dac9158c931c2e09ec1648fd2847708e47f182990fbe1f2c11d8f3904e23f5476d929484771f7c3e585e30fda1fac17a82f705be0bc46428f1b158a31c40bf9547042203641c8828503f2044411d8059005d3f8e31d87e50eee4c6496a876b04e208e46734fd385ea0b7c6b34ce799660bd46494c5f8c761f9462f9255248a0f1c3bd877119f1317e11c863b0fca186c3bb87df0f963f4c62f8ce71faa4bf46364fd584ce09c493f4ce78fbe178c76d8393030e060c02194fc98bf339c62f863f05f633e262fcc6118de0e7462f4fd3a6324b543b5827118d93f2e21091909f8b10dc21091549f87108c8cc4fad812602fa7ccc01d00f13e2e36b8d089f0f4c9c21191be9ed30e4caa3818701852fae2ef8c6b194e3ccc159829d24461084216883b24962fac9264f5f81ea3d5e01f80be97d71f7c2268beb08253d1e10881c4996b329c34a8cb49e8311349fa4c8585ea32541d08c849e7701741f74f39996a0e9c6484f379e6a0f52799cf3305660ac48ae4f33a2a20ad492a4f2988a24ef276dc5df0bba3b6a78dc2f5192a0eac5f34f0b81fe05a2776c2f919ed339e6a18ce7073a33da775c7a71a853b6e1648257003a0a4276ac7df2a893b3e2ff965491fb180447e4427806e109a763c037181d330e2108cc29d8756cc9c94ec1878a4e0a75dc607209d2f3e3148bce923b517c48e48538c1e214a297c5650a5d3ae601a964a9d6700dc9944ea78c02249a750c3c12799086e10d8eda9d2b18947944b81806e2e02745c3bf1f953a1e29395529d03034ca744e7f82f253126fdc60f1bf5352e1548d4a9cf70e8cac24e7584265522738c2132a0539ae10094d8926f) (ReplayFast.packedGroup 6 0x3284684529b861e3cf294ac14918854a4e1848c42a51715642a981852879236640193e711b14a1e2938e10a507184430b82ca9fc7341c5af85271a153ce679c8cf698d731ac63d8fe319ee0b84663527fa08249e66658d0885072d745ac82e916d1013e84d90f300ea013c1419267974e213e17a8b908d9300f41ec404f8bca43cc364804f05060ab414b82af0456426c933884f04f60b24125929524e737ac1af8db2909f17743638f3b057e09742fd8277109e08ac13b8c8d0c2601ac06c85e50bc6177c3f687eb01e63fe441d93e526aa060c0fc8111066d49b60858160a4cf41041415167871207e248ac2f524c51b2684d87e5122a1794879828305ea0b7c02782ad052e0abc115909b24c6459c13d86c90592092cb199294a2cf498c13b91672c66462c07a80f30b9637a2931c5271bd91b2617a82df0d91459e038806b04ba17942f185fb0bba1f941ac91cb02b60fc43648ff9109f459c8d0803d109d1b262ef85dd0d922d546b150ff8afe1ed2674c5230a4e34c25aac2192b2d0a0e1418d088ce304540fc4377a77e21e2141d09b0fca24542f290f3213601d4074825d009e08ac3578ce904f608fc5aa8b5f19da342c82f820507720ba440080f5197a498c164824b0da6333c87f907123164a543a5886710d2131443b88f710820f24338837726da0a0a931c5df0bf64be48c48eb9006a2104424936d1036352c6cb929325c20b24a854ce98bca43cc84d807504ba013c2fd85dd04ee2d7c6768cbf05d232f43638c8d1e7633fc9318ce908d23bb2931c0f519fa4dec930d2e3231610848c1523d85d2331291dc62707cd487e210941e96f32de4b1f521d91fe213477950d5a0364352427cef3109e4f228e5c15f06b144ae03c805b04f532e665c8840a24b007c03c5117a07a2f1a881c73f0c3943fe5af9571199d3bb601e8eeca1e740f486a4ce9a1e600f467450f7a6c203b2879d27b25b23bce3138ef2a1ab2f1c68450a7999a0bfc568509d8a2e4f6284dcca1212b208c6844ffb83fe0ea449c4c6b98f63f8c6354eedab4e37ea0e8c1772a3a54da0d2c1a503a2069a62dc039267d2fb63ef8bec959b15f473593f7034d25065668c5b18d62b841718cc68f4725043d18c6b1dda2b82494c3ef01c20b3a11dd08500ce1b1c5e141b980020f52027d0a7009e06e411c909b0476195c309934f0eda203e6f682f51cb9091e3138053101e091a11dcea9213a09ea0dcd0a7009e08ec11c81b900d603bc07989290c2609dc82085e30bbe1fb43f58c8d10764f94648c381066d24a60dc80f5214e01d4027823910c6410413d824b059243546f58db306be2e9a0dcc23b009e429c11c803f0bc61fb43f5901b192209dc494844903723fec84a50ef85ea0bdc5834c91a0361f9413d82c9192243543bd8771166e439617a82f716214356922829d244142fe0c19354a07f00fc81f50a79942013a84fc27104ca487284ec2c92081426eab79244a037406c17a82f705be2ba282fd2df25da1b4c975504f80c60962754cea920bd40f6827903c9e53025405f4b37966e0bcc70b49298f4200fc79487a10fda1fac01f89292a59416e8ae842324c5325628f8e48959b2b3417b82df05e22b0a4a0cc951282416a84ac1f901ba02fa849d269056a455a820d04120ff0bd416f8d5898f731ec16f82f118e5328683f8ca0a1130bc464350419ae20b6c6f5501183160e5276dcedb24c6107c9364c91a08249ba63dd01119220b6c63d508580ce095a650cca105da37aa83fc2f105ea321a836ce5d0a4e395a82fd22b0536457282dc2f7158d413e17b82f51601410614e9228a07f02fc7fcc0dd1ff13aa615a829d229532063fe820519013366934829d244d2f2e3ef8cd895e32bc45ed852117952bc629385251d5111260f48449059d2b3681f8acd05b22bc281fc2dd05de31ea81ecb2105e637aa816ce872aa1408670882db1b19406eb208b0f05b62bc2808c2ed05b2359264acc9512822b327fec4a509dd3f563f2877a86f3004c1bc404f809e34227ccc51f1a653ca60d680ba98b7316c17282fd159d316e56082eb18b5218e79486d510c53ca693786d724d13c6e04881ad01853bae2468d41842e172a5e3cb9915a9218e36992668f4300547cc404f809e08ec43187a117d52d566858ced05d20d845e38cbc8f432d544ee87a1197f342c1b68cec8f43097492286d5247e09dc79492192476189c02987a1057e091c42888971a16147c9ec47a18bbe177436487a1089a03d47e28cef05d232fa640d5712b560f225e3c24b199d2d565aa861d065a2f1c5f5cb9916be01d456a4bc7978e1b4c0b591ca978f05ac8e64b5b86c22d6a5aad2450da6490a4eec7e5122b1ce432b877690c7318c11d804f10c62fac31f87a3122a408410a87e5027a490c1b2954f1ff924565f59011248a1b4c09e924290c71f9439c8778904733b417d8c62901f214444b93d888930e1404d94ca824f0e14149404f96aa3f54640823b19ee185430d83970fca08e4194831d18d61ddc1708d41198e1ff477586c725f647ac9598d2309ca34bc02783c911b207fc69d93dd17f1013e01d84e519862774357887d122a22b441880ff0de6139401d8449088e013c0678bc7101e208c441891910c6049c49e933309c60c325aacc811faa08ec5aa86150c361f943bb86d504720c745f5901b1e36)) (q (ReplayFast.packedGroup 6 0x34c2d989d913b6517410287fd07721f7c35787e51a260ecc674872d28e21f346728d370aba05e473f878711b621d447c88210e96051c9d68cd4858b1aec69080d313b2276ca2e820506da1ff41dc87df0e5a278c1628cd50292204c3e68397075e0f24672887d02ea3a2a409cd130d7634842d989db13b215742c88d3702ee0fdc41b881311a621a429e8c4310af124c1848bd2858b27644ed945d0626501c7cc427da84a1b6402786af0fca149c69d8cf513b2276c69f86b70d761ff41b6820528ba34842d9827d19d233941ce83c910ee56b43a5874919aa34cc0af93ac84fb16cc67a820506da1ff469f8cc50fbe1abc5fb83a9079221ec43e887710d2215c13e8cd502921d2c6218e8b2b5a0c240b9817719ca34dc1ca8291013e156c25589e284fb034c3ef86af0fca0c4c9d68355028e079c11f8e8b058a05d413e839519c933a60bf83ad19d151ee674838f030e0a42a32c25f23a551660f780fa96b32d645544cc9999233e29a9c309280d34b6253850e99d31adc3ef8391072608a418b8291005251725b3c58326a5278e4f18b6b19d234f24f1cb6713c634b2a23c7350ef150a63ef859d0e561f22a12c6d91995504e33a86a497971d045e55411844a08a41aa53f98cfe18f29cac7df27292f5e3ef8bd691f7234c47d53ed9cf60e8c0ba9534a76318a432d53958f96483633a86a697e31cec3bc48e78d86239a4a5c31707211b6635e8d090db2013c5f8894a9f873f0c98450a78986483284ac01b0052030a5f8d38f0fca27245e3942c92971b6436086c5009e1f944a58bc78e521de236ccbc7009e1b649c782190b8e42549ee85970d7a1b0435386c713922fc4a16509595b64ec47f3cd031a16145c6804ce789562f625f8ccfd1a1a1a3c6768bf3075216145f8858b27da4c4c0c583b499b74d7c9fc4c6f875a0e425f8ccff17e64e5467e4adb9a162d7c55bc5251a011f6eacc8bca8db32f1c35e86c70db23bac7f346d98fb61fe402786c50d82252c5e390950d7a1f94292851f19ce4f743538c6f27261cbc85393cf1796052436c8bf115a62b6c55b8205280e0ea418483c92b56310a5f8c68f05fe080c6798bf1280e029c2c28317296a336aa06c17f1e794e4e1259392a80f1f7c3f284a70e5e1c325e3cbc71a0d5016255870c97d701140a24bc7a12a2f1c5f5539386260d525e3cbc716c927163f287290eed252e4a582ff138627142fc4bc78d821b14363804f0fca4e4c2918bc7271e17e468093f7894e4f9e287850b02ba0fba9efcced06be333a9e9c3cf0796142a9e7d6112bd54f360af835b27224f2611483cf0e1617e25b2c51d1a05278e5b38ce916c927864f089e30bf14efe4ec89db0bf14ec636286c70fca3ceca7953ad86260d5a9d5c03f00f9425635e9094a72b34343f98d04a7270f3c1e589db0a1614744ea538f844e08946464b678a4a14845b3538d894e508a4a5c94b129217e29c5c4a70a154e0e35e86c125db013c35352eb894e4e42934d38905b62baa664cae305ce332266cd383197931c66388ade93bb49a466c404f93ba4bac03a804f0d7a31cc976538995d60b7458052eda5da013c35e9324a5db2774976807518c54e0e1738ad495d735641798aeaa5071444941850aa6fb025c14848a99cfe22a474053618ab6079c2895269855e49a24eed2eb009e56544ee535d8f0205dc9a9c7af255352cc0d043778fe20e9c1028377266949a6954829724d14cee9a982d926754d4e6b182ed18f14d2e11f827aa66b0e9c1b68938a5fb185c3ba49dd93ba4bf499a934785b62e4299ac9dd009e1af45b949dda66a27749a392fd26960b6c6f4534ba68e013c35e8d6ea68f4bf4931804f0d7a149c6b9526385b6498a99dc2db191d4cd602792fd0d7a31ce63982ed05b23562639cc7305b6321a97ed2fd266a27746855335809e1af4994533398da33e41708cc8a66333141708cf4a6534c9463152fda5d6013caca92fca64f341c67f846719f94c96676930b85c232f297ecb5f0a4e341a975d2ed009e1af497592fd05b62baa97ed2eb16014bee7af8ea8a1ff1fc438b90fea5f314945834ac581560eac08f8ac4a5db2b54975c04f25d60bcc16e92ec9d534d4c75452ed8d7a3562975c04f19da0b9c35e8cbca5c72aac16d8aaea2271654a534b5996b20b9c5ae4c7199ea2ba61738cc4959f1d2cad64ac58d2a16140d294b30f692b0e0538bf285c70b8c5618ac505da0b645744ac595a60b845674ac385c62b0456182db15890b8e63882ef05f20b8c65d4c71a2260bcc16e8c70a5c30c3c9d152df82be0d6a7fccff929954a8e15691bca45b51942e05089a45a0a6c8af4cad8a3a32b2590cb21229e0a5c8b54b21855a0a6c910482396460bdc685404f809e208c951491583ba155a027c823122a013c81e8075174d013e02786110c2e1f943ba891521120bcc411804f20da4afc59082190b8e165c35452bf9cba4aae2928e3e9b8b0db41af8dc4a113208c6f549159a12208e84482f5122a208a844c9152112208a88bd4970d51245688b8915009e184430b87e50d521dd495582f504322fac68585250b8e165c68052ab8c22185c1658075172208646f685250b8e165c6f1528382b212ea48ad2ab207a4aac17a8de92556013c941807505ea24545c852b3849609ea955c04f0c2e18443f287751a16341c2938beaa547) (q (ReplayFast.packedGroup 6 0x5172411c5972b35138e35b86bb0fbe35dc055882309c6204c6aa48239aee15742b78d89095651f441149f3ab2a14946bf499b8a4e56546b149999332266ca2e47db84061f6c6b9495383be51623edc2031aea1adc02786ab0fb61aec2a1820304fa1fc42938953040a0e9c99a8879123e2a34aca87df1aee30244f689ef0d2a51744f98d890ada54da546c27d074e150c10195951aee35fc34a90fe92a735746b18d5b18020864243959b0d2a39d4a8d840f1ac20fdc952829905364c240e191a88fb7150c10185272b2a07ec13e804f1ac627b46c789ef0ffa4cd4a2e887d10ea14946bf8d770d2a02ac2c294b506ee355438783170fb5150e101827d0a864b8c16e82f316e1150e101854291ef0eacac093572b41150e13e804f2036213c47b82dd0a8523de575827c914b02ac08f8581227645c419487c71d51213e4278af305e6359a427c2dd05b62c422a1c6b90d761f94292851f12ae255458c8543163520ce35c86bb0fca149454693e7149238f452384a728b9208e20985528fb751745e99407092612ac28f95151b091b662938d8c8d2309f4101907e887719fc1474203840610ec35e8ba68877213c101c6bd009e10ec1018691271e1b649068823149a1f6a411c6bd08764afa36cc691040610ec41186bd04fa013c70886bd1d7a0db43fe8205271e1af454d942d0db256649ca8397079221f4418920d1d0a50a44198c550aba164405581a302ee3ada36cc6bd15e11a4635e843b04fa2cdc10188230d2209f435e89530db2013c57e827d0d7a22941798525165d229635e86938a4a3812348ce1105e62cd2101c43b0d7a3974027843b04064e3c34886bd0d8a1b1c3f28a4d285a4fdc64a46918d7a10ec95542038d22013c35e9413087609f459b820305e62ce4102933510fa20c41d38525165e4f740608abf1652161405581a30d2a05dc8db858b1665080e13e86bd08762cdc02789530db250b43488693161e080c70c87f127ba30846fb858501561a54a5a8dcd0a3e0c5ca038e0a8d271af421d8e0504fa149459b46918876208c35e827d009e3af454d8a991d7e38443f8942d074e0db410283c910f621a4578851f1d624bac6e0874b02924d4c1a3443b8d2223dc21d821912862ae221dc8f7271e1a4413e82f510461af4363804f145237fca169383158a5664a1493951066307c1cb855d0b2207ec7068df502ee0fdc34984690156068c452843a958b09f417a8823158923de348827d05ee0bd441186bd009e1b644a98b0d11ee2bf690687da91ef09f447b90e4959f1af490648f784fa0bd417b92f88f3f013c906469184fa0bd4411804f0f3e23dc34893dd15711a469c786bd28261b0436387df145237fc70a942d0d222b146fa846913e638341fb840f09124c7a562ce1312eb149470148f78f3e09f417b82f510462c349ee87df04fa0bd417b879f1626013c35e89530db250b44ba88f7160525d61d0876515f923de13e82f505ee2c1c58986910d8e2c142d9804f0d7a254c36c942d21ca1fe43d187df0d5e1f9487f892d27261d9457a8acf15f91e7e13e82f505e2208c027879f271e2ae447b827d05ea37bc9c7804f0d7a504c13e82f50d8e1f7c3f28a1d285a306c34883ab12ea0ed439783170e1a12ac6f08ddf0fe6379a4bacde11bbe16143f993130b16379a47bc6c70fbe1f947098c1f1452323c6ff8e150ff20eaca1685b30d221cbc9c98da306ce052447b87830f02372c4ba8e0c91ef1d2c1de87df0d5e1f9447a88f7125a21a43d88c430ae20c24a028e0c957309f417a8ded04fa0bd42928de28f3f013c35e941304fa0bdc17a88230d8e1f9487287a30db2254c5828b0d16262ae43fc942d0b661a441d58ac521de1cbc9c98af506ce0524585879f076a0c5ca03851f16111e7e98c879f26252c2e2c58b0b0fe62c0a3cfc74b077a1f7c35787e50ae21e7c58588f7095621a4949870c958b1fe438b8ac51605348615782ad2289339e38b8ac49047208c35e8ba71046213e427827c90471af42de906d10464e3c29386c70d8a013c3f28a51285a3cec816955f2716392a411c5271045339614e922299b34d34a194ab7aade55b23b2c3ad062e1d924f9c59319cd25d625583170e19258e4ba836713e525364a683671289254e4a9896105e628aa4a9c2f505ee254236cc6d9145a0bcc4b146d985ea0bdc4a9427d84fa2adc36c86591fa91b6636c932899ab27244e385f8998f148c6804bf98c52197a13ec6d904fa2fe4664807526652fe613e94250db2331c5fc8cd8998f331c13e804f0fca339435b86b919a9344e01083ee99cb09f4a1286d919b331ac79c807515c1335668389c9138e146c2fc938d1a05331e45686d9156e2fe6aca89da96b31f043554ab7a84a3422456cd0b1a021484683427d915a50945b4827d0db256545ac48ad9a1609f445693dd156d278e2cd83b30f9d22b613e8ab7197e22b4aca86d913b7336467648ada84a1b640278cc719ee3ce45fc820515c2086468a920d1796350c1d4893910fa22b42e385cb0b1611942418d391d02348a409c3af102523ee2d98e7f0f0e23ea469cd1b1a1e0fdc695485799e233041738ad890271adc3ef831728f5150e9fb945c84fb2d7c13e8d0a858b077c287427da84a1b64027827d0a4e0b1469d417987ee05e43c393e310ae150a162ccf5198a0b145fb86bb1a42) (ReplayFast.packedGroup 6 0x360602284e9159935fe37887209ac7226c2014c7785b631da64fc7350cc1326664c8467193d18a631486110cbd32be70882e51ac531e665782e918f135ee28b8e469aef391c28c8ba498ab31547124af1946a291c2388a4a957f1afc9f78abe949f293c57889769aeb119c7194b4f9946327c2938b4e9acb1cd43ba4d61898613649964b0984522c22586c03b09ca4f6a385c70b1619357604382a12bb5353e84982af235e0ab48494c139826306c676839f1b8d2fb63ef87cb17da353a6aad3cf16b9353e39688e69a8754aca734d398aca39b2609cc13074a0e6c66e4c1397e60e646094d2b844608dc0174b5ba79e2d6c5b54d23875e0e4a674d19925420a8492a4ce787360e9466f4cbf873e372264ad559096d28a600c8027018527ce4f98a291c8214647254c55a66e395a4ffccbf16bd258e4b189fe8ccb05dc2b286648e9727f453a89af14ca284c549874b0ade23ea60fc2390d4d30263078eec946311b470e496394620db44b14c0794a2149c5244c059b6611b46d64c03a05a38925e6c7e5288e034a517c10d028925ce517852712e52e5636c902d17292f26751851d17991c36566870c82973f6ca2f814b17912ffe81686d917492f4e08c84f296e315b45b84bcb8f0605d45e2d2a90f6127fe4ff8992972f108c96e4b8f83ce07bc050935e970b19f4226840e83ab07541be4b3584162cd25bbd427086a55725b8c7f7073a39fca5195a0966b029c2bd94688493014c1244b118b06526a573c5970f992ace5738ab295df37cc70282e71b012bb65838b2f05d22bb2573caef05fe2b9a584cb09005d207e87b85c081db207c0764b0d823212ea577caef1b492bee74e8b1495f3014c91d4af5807e01e2559caf515662be255acab51f8e0db41b38af4956b2c4455a835f15f52bbe1758d4695cf0b9c6a74ab385d22b9a1bfc6db06fd2abe5598aaf05fe2c32559caef16692abe70882e71b192aae559963b155e0ba45554b0d85d6358a559cb9715660b9c5bb4aef95de0ba458646d982c640b436c85251c792ce608784ee966f006401380bc9667565403a897496371f7c3f2936096270ea40e84a3192c60d844b749ff94620d7c4ff4b0f8f824d0a585c6170d452c263f687eb022219c257ec187217d2bce10c80db090603ea578c527148d2a8e114811526a927c65518a2f05d227c2575c7fd07912b3608781448d271a4c6ef4ac58a4e147c7584abf81b61172259c4b30e192ae65c28361172d2a366e28b8e945b14444ba4a298a4a147c71c49f397422e8c28b8ba893db15942bb8e3a93c7338c4ba499ba85e12224ccc63107d525d6ab0956891ef4f4cabb48a594a2204e524851b14811f6e6f28ded0a2e378a349ce2705d235a2348cdeb1bd211b42388df08a870804566437f8c224ec2166c5850ae239f2102c67d0825080e048808f03f1069e03083ee81a7034c0d38ca104f9069e06986bd18e609f20bdc09b03f1034e0bd827d01a640f20bdc27d01a61af493440d380ea034a0bcc20f026e0724039806d02f605f4017822304520cc20a5c51b1789034e13e820301a64d1c5b940d381a6081413e817905b61a4470b814b27ba4a1a0a5c6931c2d034e102827d02f20b6c34885431c2e080c069827d05b64a1a069c27d05b630840fd804f0fbe0864069920d1bee2f2c0558e190fe20eac2c2869503a20b347078dcd0b16062c2e491b70ab2120c33e93f481a709f416d8c2103f628b451583bf009e1f7c702811f0fb638649068df7015616040d387cf0f9616343968e0f11ce16bc0bb8e01033e034c415882d106e23440a581491cfe382c6d292e11b99069e13e82db184238146fb85810156047c0fd8397075e069c21d8dcd105609fc0ba886f114a0dfc47b878723ae163470747db8fb637da102c27d02f20b6c2a1820524c6565470946d99d0e3962102c543040a1b64411804f102523de02280c3106700940a244e39b86493414c9226840b013c13e854302f20b6c10286d91836138c409c52710651b662a1959504fa05e416d852712e908162a1959504090b36ac0817511ee21c415a944c840b07ec0c786b70d7609f40bc82db009e1f7c35582050a4e38545138a291bea1fc42c2945d01561a54a5a8dcb059a12ac0c5855b26f64fd41c98395063a3aa2166cdf51bfe1694706840f0599081613e817905b6149c70a8e030fb637d20bcc691040609f402787df02f2364436c8c0b241a081429389e32041081610181790d2235e436c8c0b1b2209f46c986951aca08141d3933510f2247c87f8d810a4e4f7481046d98d22080c0bc8d910a8609f436c8d931026149c81082191285204e0bc8691040636442928d808db31a4410181791b22150c13e86d9043235e434a85850fb636046b283ab0fe207ec99a8879123e54dc2e3858b1b151f6e3f88ce68db31a4410181790db23642271c5992b3505e61018d730fb6150c101827d009e138c4cd852702f20e64409859b19d23552409c9f3133105e6546836d040a1ff402783c910fa21dc43a886f1572166c4f689ef28ba17dc2fa86bb1af6204c6aa83b30e5a51c40bc8d8895732a3435d804f180a30244cc959b0aba16346038e7f13e52a36601859b1aed27ce4098bfe9337138c60085271ac6166e2cd959a89c709f402781fb13361ff41b683a5079221f4418852713e6208c4f689ef09c6)))) (q (q (ReplayFast.packedGroup 6 0x3eaa23dc5b30b6203a445a804b00ba11ec215842d127e133468a88bd11220f848588611216d11ee2d985b10b5a411c23d88b1100e0f8485886151f1d22d626c88b4927f10bc20c9012916b03a42fd88b5085e10ac2168419127e404c954c3d728163452809c5df1da2184478c911521a6578c8804ed1a2363c7c86c95e3220d34562d785b10de2126a49fc03d127e2f2630886151f6122d62d985ad08f622d41e8493f807600dc01e85e30b563b447d58f191ece186407980ef22522f249f2842d0daa404c14e8d148f4b00fc9f78457012a15349d381f8899716bc2d886f109961e9449f849a8f4b16bc2d687a50996161a952c095005d3dce2d785b1099a1bc47b9941ea4fb1e942c34f73a816126a776d27d1dda3dcc2d785b1007610bc215842d08323c94890913521ba19e4af1910f0202133c24e88c111120f5c300860f225e57bc7db5295811e02549b852938b6616bc33483fea50f16cc2d895f4a4fb3bb47b985b10b5a136c4408889119614ac0b59076a4df0224200526383321622927c5af0b62040424e523b821e00ba908c7532845483e71393d71c39475e0de9472a08f16cc2d691d69ddb411c7db85b30b5a3bb4792842f01d6475e6fd88b508f53bb68238fb70c1e16cc2d691d71bf640f444288b308f60bdc17e8eeca3af10ac20c912121ba06fca3a503d8b6616b481e50478b6616bc2d885ad044601249078f2523ae57bc89786010dae11e445888b3100e223c45d888507aa000c0029369080242ec86e83cb00ba0254017810f021a443c82386f90945483e01b842f009216cc2d680eb08f6483c4598279110a5464897520f806e10bc2d985ad08f622cc442941518da44d28ebc04908561064890960121b9472e37c830a896f152425d84b70eae53ca57dc66908092bde3078af691b3083446c41218086016c090446f95f63a74712846f1c3910ee21d961326e146be1e187550fdd0d263a387e5069208fc16a47858d7a04a239fd495090e1e149ea935b182e1cfc6de4d9b813e366a282c505153943fe24280d92702019e03390fea3530ecc3e851a38ca619342fc51718d7617240f08460a227013c9ad5089a1120ab414b9176958702a456150ff8c720fba87bc75b0a2143be1c39538a0db1af49c0906d05a143962f385df0cc142fe908841f2409424e00e80dd04b24e02381c7070e061fba842cda126f641fe06e9376a0db0374149503d9bf622d423c502d8c5e096245ac8b5110d408637e86fb0fdd230e379810502d2230c24f4fdb82620504a3c4fc78c22196a7ccc7510e9e17e27a0d47f0e9e1c943bb4f3982a6085c3aa947702e20c9c3bc4ec78ea61dd275fc4810d761ba2319c211090a036c31980fa9d7308447a387c7038d304601384148c67121406d8e530d764dc42dd859b0422028c37386e90d3e3b8431695ef2692386c3c68fe51d7230440fc8261037a51c4319812900ea2ffa75ec1c70146098275cc50500ca0fc275bc7530a212d0630589250de62d02577c3ad2a8d1e1606c878495db2bbc57644178cf2105a755c6350fdd3a2e62b865a93333d0c16a86c7133105f609a812b078a51e40fc817d29993a1ead2802f28f2016c16a4e0584be09ac93e4b2f8bd2196a583cb071c0a0bfc1798d2e960f2c1c59782f515b1381667890ef1c09344e2f68d12834f17a40d3470186621c0418d4e858bba5882030c3f100c24dc272ec05d00f5392e340840e9c8319dc35241d590f621dc434886f03aa0d1a70cc7df17ce1b925f4c6530c9a08f25f3c64f0caa08f2006c00d02c904a632c86e8824704a4002812297cb2f945f482e917cd31866308b569c2b1394afe44278c02109a709c6071d8d384630293a09b17183c6c54d81837e3602691c78f1a4534b63ab8d2c9c1f1d649c94e0d86ce4a526ffc217128537e63048eb88ecb1e4c3b24dc58f1a444a6dcc75f2395367e31c90849af719f47a048af8b6622ba64fcdc51af6396428a8e4a98ff31fc6cf8c9f1bf1367e1ae836b1b71327e1b28d9e8e7f00fc07a8dfe8c671cfc64f423b8c6608ea705c9532b6911462288bc29c070cc43e183368c531b6c3144e018f8e1f0419d4dffa956030a63ac2fb05d231d26e6d3f3085a37326fac2190b9137ce21a842b23092f2607a86ea9323010c636498b97923aaa491c98b124626424c5cdf31316147c5434df38a4e146c4c24ce9857a33a26bdcdc50a4235ea6e2ce3d1c82146c71c42bd857a3712673c67d081d2fd66778ce717e93736217841923510af615e82a70572452a6e2cdc522a20a8c8b64dc585763712010c019004201f2658c05d17852d4e6588cab0a3e2d4a6e5c4d909b6130c9074dc98c221a9a6bcc2e11af1363631884551e75362602d8d88995f161c656c8df110d32a620f91a2991f493c266925687f70fec441411b8c1e00f408d4c798c1600ec27294870e4531b630c80c4902f22cc40b42558c660952630ccaf05c20bec6c64b5798f2323a5a8cc6116ae146c5a84c618a4e32b2475c7ff11d6170262ecc6118da0d8462e4c7f995232241b08c7e969331845a4836d18d9371615482bd2445370e27b8bfe946328c47134dc1811a580a6d6d4c912553696211924a9b4751f46d04ccd86d60d946664d938202133ca284d91925653246fd4d8f867628bc1994d8b8c0e18049374d898c66095a6c2c6f127b5) (q (ReplayFast.packedGroup 6 0x78423285cb08b1144e2178f1e88b304240fa85ab00ee116481085ad08ca144c608845b079a291c2fd92ea98231f7428192be8a2707d40f785ab08ca1fbc28983cb07d2115c2d68a470f2228d471245138a26153c22d4459821207bc3f284590a212cde2d5842b16221fbc2a5842d22352c462168ed294b7160ca8b8b10948701dc2d590210e8a1fbc30d86130a96445488d8fa50da210b481e47a58c261d12084c0770b5e16b42328109166e1f943d286ff0a1e077c2e58e4e8f4b1f949e984bf2506115403b8a4311ce186c30b8613146a1e9452d4b37821201dc2d5846526e211844ac83e9166e1a242d7846524de50849c28e50948716bc5214b37879a01dc52d86170cf2304252dc4bf09b6130c7b6944f220d22d61e686171169042603b85ab08ca04249b88461079a10241f485fb12b217e4a21822505ae16b42328a472842279c4aaca1b05ce25524acd0210dfe1bec0f8850e8bf701dc30b87570c2616b4232842d0bf6389436885c50a8a130c88047578986134c88385452235042603b85ad08ca25643ab8617021215142e28e2510cb10b4432475780ee11944ac86ff0fca4f4c35f86c30eae17e2084c0770c36184c51a81090f4b1e9494990d31f2a1b4481e47a5911e220c44e88b30f4a37ec7d54109946a01dc30986170c36436489481091f6128d603b861712b710b420c90d892b31f94955850f08aa21ca3abc6bb0fca119451a92e30b8a5084a5485cb0b1a2cdc0ef94130a2211546e640779dda4ca496e84650b96078c0f081df24fa17142c59421263201dc2d58959265a297452d875692b3256c4ac8757a63e1d5c3f288e7095a143a3abc7910fde4dc43ab84090bf14cb699492dd08ca49f42e2858b0b1a1574a5484751856378c72187b18fb207643ea83a92b3a20c449987b10d124e1471f5329a5ba49f423285c50b1616cc7768e2aa63f17a42f683e925d530667218c191c3d4c6696e927d08ca17142c585b11c723bb626c8eeca6273a442c585c4830b061401752dd8b6616b496e8e30a5f312b43ab93e6a5bb49f403b85ab0b5a119496e83cf171a12b452388e725d6140c1f487910bf210249b881f50fdd4bae473845b08c210240f790f70bf14b762d885ad25ba391a439c1e703de21cc2ad52dda4fa119495592dd0fca1f7c22a95910a1d4b7623292ab07d20f2c93e80770b5a4b745238790a5bb119495592dd0a1216ac0f887eea5c716b452352dd88ca4aac1f483cb24fa01dc2d6850f0fba1d5c95f93710812291c2fc52bf83d2115c2ad52ab8a1a142c0f787e508c10b162e587530589304660885f89c8b16bc2d88e44a4fb49bc95484650b5e50846f3ce510b6616bc7178de7163a1aec9b88d9b05ce20bc6b64e519ca249f471152a988ca07842e5527d88ea2c72937c5af0b5a393a907c1ef0a25475e2a985550fbe547a823c18b297d1e5658d845a8f231e443ca85f8a0271a3c88d4ed181b61182762c60b20252e362d885ad1c8d2ab604e841491df006401581449067005441948b98c561d5c2fc40038b6616bc00148b791c2162245ac6790bf122c601b901911360f52203c5b30b5e023433984068c3b165435545fb8b66483a23cc04523ad04262d985af0b5a1b5c23c88b1116e223c48383ff0ba6190a03bceed0bf601dc084861d117210ac45a48b98bf6446c21688b490cb10ac88d47a58b6616b421686d108f118762fd8619117210ac7d2803d0b6216b426c876910ca0f5a23fc84b11dd042603b8eed0bf6042421788b4821311fc03b8eed0bca178c2ef85fb0b56187455684cd20263454018803b117a23044488889250e0f4421684190f4a18647b690b71da643640df92bf02111e962f285e30bbe16ac7628f2b1f1e3e5402e81bf021302549fa802f02121e92556ceed00ee11fc30e85df0bf62ab430c8f9f2bc63e5420c88b48007224c403889f1106100400183d4955b3bb403b855d0bbe22e421684191da122e62fd88b58b6216b426c876907a2219646485288c3b17ec2d985ad1dba186478f842d0da211e44598885116911fe03b863b1dda08ac30e904724de10642fd803d2026177c45c86a90d9611fc5c680c1037e2ab401e84e510c92e362fd803d202617842ef8f0d1e0a33ac2a28025097612fc432c3d710ca2e3223fc6cb0bf600f42d985ad01d211fc45988850c4122e69378419007a16cc2d687c724fa03a436b826d08fe57fc45c527d8bf600f480985e124fa3c1486380c11ed616542ce84baa4fb17ec01e90130bc2177c93e8f0d1df6151449f8d9b1dae3ba414f84e5121d49f6af193ef1c360302937c6d72079411e21780eb208d40662d985af24dd2ab67a895e31eb511ee0df94b880ef3bb42fd807709b210b42d985ad08f60f4249fc4e9289d22d626c83d08dab13a4556447b910a22cc36a8478846316bc2d6927c80ef11ec2fd88b5007a404c49f90471bf640f4441888d111e212c40392ab0c22441c95f807725523db203bced30bca178c2d985af0b560104087802f0106100486c8095013a027c04c8f1f20324e74118825d00ed4afe2d985b1009601741f090b6a55722d46fd8883100e223442585b30b624aa47b392ab009601741f090b0a55701046fd8889119616c42d684d90a56058c03b825d02354aa617b892e927f10ac49f5013899a4aa25e4d40b07ad22d65e491290c32) (ReplayFast.packedGroup 6 0xe6874860f007a00e420c961a86873c5437b8035007211041a1825d07f224e43b3865f0c22447421b88528ecf11043b38342927303a478a81f703ca1b2c49c911d0dc203ea49cc437127a330c44690cf103a2ec4b11900e87f30fe42da85bb08de43a23b3c62f04be3f7a220cf15006a00e4307933f1092222c37b8eb30882433a37bc4bf09b21bdc8914441927a3e4c88e403992721d9c01c861705561104848497f81263d7a439c5b50b762e0a01cc0390ecf0a5c80743738832358c6fd403980720ab478a4039812621cc01c903b07023a6c49c403992fe448c3d888651272139401c860d1d360dcc3b3830c92ff21cc7b182ad12fd246e306891b1afd25fe78a809312b70114b1a4939855e4472439c2ab21211ec608080ff0f61219637986f10f6340ec5c490fc89a3040426886f109411e5601e803b23811d0e3a191df099a47723a1c4e5099e4b0a39bccb9267d1c9e6cf80e500cd0df60c082130b1e0722162c7530a15077639b87270bf10626a2e86e8821318b41f54077821216cc2d78e2f03ba04242d98e1d00ee185c2ef8109146a4fd40c441dd88ca1d0c73a810900ee1f642d981d903a61f542d881dd0bd2172c1628217185211943a187b1021201dc38787d90b6607640e987d506fa12947158e371bc2296c5cf437d88ca1d0c3d8810900ee1c3c3ec85b303b2074c3ea85b11bfa3a645dd8a5b2625077623287431cea1ec408480770fb216cc0ec81d30faa16c40ee86fd0dfe1e546fe8c4710ca162c1be48659d323a443878a5b1a822eea3cac10925f1077623287430f62042403b870f0fb216cc0ec81d30faa16c42e5821704260b140ee8a7114f2269c4bf8a21094a296c53741dd88ca16c43ea81d303b216cc3ec807702121d0c16283cf0b9607743d887910bf21e542c584a50aae219473147b18b1a17123cac4650b621f540e981d90b661f6403b81090e860b142e5821703c61c3c2d587450b8a15143ca87b112b619d43f787531d2237f474c8a5b17751ec66f88e691756296c73047958e86084c10c81e3021216cc2d585b1188e2af461c875308ea1fbc35b8c48858b172c109821703ba1c3c28985c50b161d141628e911bfa3a645dd8a5b188d144e2c6937e831310b42894185831206123abc03f25491d0e2d685b3021238c22e4ccad0b11155e3c888b50ab1116640383de88ab09dc09e437d8aae07742e4410980ee11941be845902121bfc37d845524de21cc287445580ee042437f84590b5611944ac84552555042603b875706fa04242d687431c791d5e23284590eae1e541be85ab0b5a291c3d84795879e0f341e587948f63239c98f92eb0f2217e4204937103ea30443f7475786fa49ba396c7910bf210242ac45fbab3e00e407f941c88b32e341bec37d01d253042d784650b96078422c858b1bcd116623294a906fa53042ae81090b5e30ac71d8de30b1a387c72184750f610df6a6085af08ca0df42c5942116390df6084846528422c62084c45906fa1d8c08484bf00ee16bc2d885ad08ca3abc39687570bf6313c49c87450c2e2f4249cc6fd0dfe2f622fdc5b10b5a3ad425f85ab0b063b3449c86bb204217ec3a249398b6216b475a8eb11cee4d0c80947578e5a0df43b184bf00ee1d5c81485ef0c2e1aaa3abc1090b6216b43968eb50b5e3abc03b84651272184c9eb8eb11cee1d5c51a4939821216c42d68e7700ee12fc396837d0ec61d142ae85a90b5e16b42d881091d5e01dc37f86fd1aa21bec3968eb506fa1d8c25f8b1114861aec75887578d1e1d5a396c5af0b5a16c40848eaf097e01dc2d584650f1a32ac49c85950f8239dc3968a8726e2116c0fa80db257e4084a1e8dcf1b992a1e2d885ad00ee1f046558a8715122fb2396c10908ca01dc65589390f821cb430d861322051cb62d785ad0b620424757840908ca01dc65589391cee1f043c68a8715121cb45f685f90b5e16b42d88eaf0b5611945888b3718ae18d437184611d62036c23a8b30927316bc2d685b11d5e1e345438a89097e16ac49c84091cee361c6278581211e375cac68dbe9baf423c2d785ad0b623abc3c684bf097215441c88dbf9bae0e6c7044d878f1a1f3c30b81811c361bfc34585f911ce07240f081e31d561182655c5ad0b6201dc3e287c317a3219473b4939a5161bfc8eb492183161e641c8437d88b216c408485ad1272313c49080770e6a3ad4726810908b224842d685b106fa2f4449c8c4f00ee1cd475a8583195612fc2d4908e995716c42d680770e6a3ad438787d903b2074c3ea839706421ebca3b8933126a36fc418887f034638240e987d50b6216b41e480eb06ba2cc403a8caa927311642d681090b620df45e8892100ee119439a81371c12394449c83ad1a66117c16d8d869273136c7a2457f899e441a1bec10908b2248403b85b10b5a2a1c54485af1d5e1c3c3ec85ab03b2074c3ea87390e6a1ca475a88e71c12394476981cf1bae15fc496893510de21fc1be893906120da41af8cab1b7e46bc1aa82510f2115fe3d7857f1ced3b4e3aa8dbf1cee0d7c2bf9017079139462d885ad1d6a0e9c6994e4d875634ca22cc10908b2119473a80770e1e1f640ec81d30faa16c42e585c5042e16346f28c2d1746393452dc3a914b539163168fe488b33914084c4590b5e16b40848e4e8bf7185c30986e282134aa408444598212))) (q (ReplayFast.packedGroup 6 0xfbc2f485dd095a00848628d9f07963316833848703111cb6662872d190d33168628cc51a26429c6b5c4870dd1344e6cf84ad20cd33166628c9705c235a2662cd1318d24cec1708cc49a27017463590a7218a1ba424283ef0c6a3dfc0aa8d130dca03c423282151eca0f2c106880321d20b847d4936b10321fbc0b9877f1ad62cd46b64fa9800e099c12f89911f5143a66398c62989b15842bd85731899435e06d848501f5433e0aa95b4a18b12b409e862d1966429c330848526b542bea5e85a4a13f10dc21190d6a12300f401b91549d3318d43a98fe4895b12b46354e059c0a427c74c4f458a8e1e6a75acf4504be3ad27a2d16504da4522256c05d095a12146598f450ef527d621a842321951cb66399324895b31ac6cf8f6500ba0f2c85386e926b61b9c3168cb31fca036c6f387530cf24f348488215242203ec77095e3095a153c2a8872d273227d44dd89e70482001a853c6bb196142469d5802112a603ec8d18ddd03c61c1c5ed508f8cea19dc3f75067a0ce31aa634d33b18d1403e307900e95931b2c64482ff1591419e3d180d31bf9413e16394f51d3540f6190877ca07750b42fc867b26ed0d361a69166a03719d433d9498840b548c102901a9d630bec17c8b2899132c0c7588c8885130a243609498a0374dec168501789b6392a254c4a9202705646ee47318dfe12ea206c0df08191c9639287310bf1403e01e95a707ad3f7e60b953c82fb083c0be81709f4f07840b84fa589b613648ff4f95aa464dea5a9c4a909e52d465a88b529ec7130c8d84f458c6a1d4c1f94ed3853a3b4a78ac42f006e0f52776c32b0ef93b4e160866b165a0024140435b8eaa0d6a767c5a90b4a15142794db7853600dc6db4e518cf63942766c08901611a36305868c9d6b099c8ad4eb185fa37da47ec26d11f93abe30086251e6d3a66702921904ce490a677c0d30dd131966328cef05f22b5a702c26d1c093a4660b80c29ceb490c3b492469cd31f943744e519d360a3c04b82d4881b10349b84dad823637ec1788dac9c9b09ac725c60f2c3d390e135811a902b00dc04380b1102a20749b6888d0502173c1ea4e1b8f822c2a704c7530ef537f606c82d49be301e4021827a9bcf036c35d848526e137763a9850e9baf08042b285c09bab19ec41d41dd83ba3b1a6dfc153209d361e1cb82ab1e6535e613e86e49ae31d7c96f4c498c4a3c8a561c9191d9d21665618ad490ab139c624430590aa2164182461b8c3603126b1c6232c11356e15f8d4a9aab112c0334d198ca63e62668cd9b105e104265cc099089e1042655c54b1c9531d612c943b00be4dda083c107106d313e22583ee98931bfc2a284ba9873092c16a4c118eaa52c25f6c1750746068a0e8c57103a110ee14680df08752f8e30886e10d452e0626f8b8097c315147334bdb8b7253aa5e8d4e306352efe2f086a2977b185c3534bbb88460f4a5dac60d1bb92ece13b837f05a92eae10881c8973f2a345f04b97808248ea5adcb5b17b62ecc2348bbc96b72ed45df4b3783ce0e4259ac56107ee2cc62e095010a81252e3c9894a962311cc59a4ae184aa50ec3744abd81b232349bb81f90d8a413a543c1e7038905ee146809702f525f639a877c92f725f44bd802e94f304148e544158cf21052538c6510cae17e2537d26d03f1296e2f985e50d55296652c91850832460a52cc42f172d0a7e8ae829f22e9290e5218c891ab60b946fb4a4398ea35e46534343885a0d0a51aca351a320e7466f4a35874e0e646ea49a796b6355249cc4c309b246ca056c035046a574c05648658be6179435147b18be2178c35147ab8bce55ca3b3c3c50d7a1fba37bc6590ef519c61e181570ce21d541ab431186220d4a34ed4f7038919cea2e86e48a6f112c659444199a233bc1b08d1688631894322441ba696001a1a1cb4b085e10ac8db421f89b6429a046c66b0d3900e61a18165011a119401c8fa70fd607dc37486d7088210c410f911d011a0d0c0b286d70fd6119437480391f4e16ec9ff85dd0bbe42cc29b90af0836433a220c27305aa41046844431811a0d0c0b286d70fd6119437480391f4e010c0fb8c6d04e63f7c16a84312a82403c1608d708863079401c8fa703ee1fac13982d5011a0d0c0b286d708ca1ba478a80fb01d6406c570421fa23a02341a181650dae1fac23286e903ee079478a80fb01d610c2046c6f700723e9c1a183bb0076059430083d7043e220c4448913011a0034220408d8fd607dc2db85bb047e19cc0418411219e108c210808d1e2a44743d5900e843f43a41a181650c0200e47d383bb00760f54443890d1112244c446881d11061d9c86787b11e2a03d4432900f011a087a432c0391f4e010c24c816503ca07b404081c9065611023d8c34302ca180401c8fa7077600ec1ea8883111a2074443890d0ece433c02186cd093202243398fdf001a09cc891886518da4474334883d09ee2962339c0391f4e0d0c1dd803b0f6208744028be300a642ba10fc0391f4e0d0c1dd803b0f6205943668601043e19cc402883d17c62194857912300a600323b3d36d00723e9c1a183bb007605943008bb10a723e4c3b3900f1e2a44746a5962305d643123b3cbb10a723e4c8078f1505524472220d12320ce219476743f98dc21aa21a1c0392bde3e9a01cc3430b6a16ec5c185bb068616dc01c93fd219d) (q (ReplayFast.packedGroup 6 0x11dc053846514ae299a052c4ff0a020292223c3a9154e265439d8c92869714d40c7834707fa15742d284471512299450e83f70a8217d42f185f10bd60d2a2a0c3cb079a0f3c97f84fb260d111e0bb83cf040227544f284470a8229a2223ca1d08ce0fdc10081771006170447288d113ee229c22349f7879e2a3c2a0c73325b9111e2a0853d0fae13ec22349e58bea00b401185e3005217c42f5801b130a25ec1fb8467143a200c2e08b3111ca1f5c45388d1088e13ec29e49d5879e14745478a610e6613cc08e8a1d08ce08040bb8803245a219e1d289d4868f0d1c8b28a50840f148c10390e90b3a29a455384672b050d1e1fe83cb079e455428681df03ce0d1c43385270a42260c123955512cd091e2ae818f048d219e1fe834707960f3c8aa850d03be079c2ae898d0a4a29fcaaa8246868f4f4c1e583cf170e45948aa850d12c607bc1e687e508c6079c3ee855b0bea178c4fb834710ce23a43a289e5130626244ca89810e2e0fdc97249e58a4a28f2474c5991345219e8aa887710ce16644d24877805a008c014801b12f5219e2928a5c868f4f4c1e583cf0a1a1d1c5c3916522aa258c0a38365068e219c43b88e9005a008c014801b13ca25ea4fbc597178123a69e983cb079e14343a38b8722ca45544b1814706ca0d1c433887710d621d40f783cd0fca118c0f387dd0ab615744f28989132a23a44c049e583f625be50e8ffb15d60e944f248e987ee4f421b2c3cb079e2e1c4fb4247848e0f2c1e78b870bea178c2f885eb0a4e26bc4fe81fb1c1a0d9c4338877143a2bac1a5c3a5277d091e1e583cf0a1a07bc1e693d30fca118c0f387dd0ab6051c3a3915522ca2e1c27c802d004600a400d898912de264c4c08967131a25ec233820102ee1fec1fb85c1166a23a447287d710d2229c621834b1d02111c1b282469783455451e89791777459449ac52514a11e5649a887f1ff50ff65e083970bea178c2f885eb079a1e545dd811d038228f48a6831f027e47044c289ab23b636141fe9237257a45f42118e4287fb1e545dd81c1178245348e08397023a28f42f885eb027e178c2fa89851356476c18f860b23ba1bc438f93db123200141fe4d85879e4ad48bc92b1006e36128edc1fb0aba0f342938a890b16165c5308a85152205dc3c087f1178a4d74344876d24c147065dd8bc1147a04fc18f916507960f3c5c3896322f248bc15695fca29b0c7c8a6519f8eaa1de2052c3cb079e467c052925aa29b0f2c8ee84fb24624abc95d803d0eda3612052c0a52bf92eee3ca8c23178228f23cacbc1065a0c848ee87951776476c72691c097770f340809235245e4534919965928362eea91ac60f2bfa51440b582ad22f147761e792351c9a4ac25e0c3cf0986136c5e0832d064247725e0c4d909860f3c6e5831f25852dbe01e860f083e2dbc5e052e38c1e4ed2970c75506a94b7e21f8f15113631f296ec13f09e54afe0bf838c923700f4266891a834b16c42d784a281db06940fe80eca557183cad452a9827e13c2952d0470b4d4a2e014801b2c554a0e51c848b07ee43f4522527d979a526234dc66908421a6a936c0230bd609d412c4b37861e0d541a987dd166d1bde3aa86f6a48f4f0c1eb523b8fba1de2124c62704914866195832f03992a5e3ee87ca94af2a5c52b52118ac222a23e8c7410fa147fe0e084f2952f0f2c1e6911c93670f2c1e686bb0902116a39fc6bd0e7d26b64d68a971365376e2c68ddaa3af0f2c1e785b10b6626048918a72940b0f341e78a05208e29123ffd1d7153e1ffc55251d78ff21fec54d51cb879e46de0a184f0952f2a5c55051b3879e1cec2774a978aca2a5a6edc3cd079e376a8baca9314260e8c9ae49ad935a15c42be8a92935b26bc2b189ac97db029c5f650fd8b1e43f2363c6c707960f340728462a2cf079c0ef81c8a2cb1d4c9e9515d87960f3435d8462a2ab0f2c1e7912382aa143288ec6bb08b543f60c09524a1d3149c28e90e915021d4c53e50e98a3a4f4c53e505b81ca4dd25e1c20f026e07224ccc42314b919ce2ee85e90c9a19ca393cc91067508ee56382f3190d008611d90a7178600841e28f6526b22d5c3f7935916ae429c393868313313f167e2905a97872f0c010823b2a4632cca454f7f95aa0be46764999a14e1c9c4cc8d6e8e4f4f14393937693331c9c9ac815f13320a4c1c583569787008411d90a71eca2f0c2f386350c7241b47508eac9787008479d882f2a464d646b780e50476429c4cc867b178535be7a195231efd2f0e970829293333d941e580152a9a35bc72e423b804243a403f80d9133201745e1935916ae019c417823b2a9a0f147b292e105261a0c3f750e980423d941e590e92a46039441786c71e864d646b787a2a1d3008402e8067178603643d14ca782aa05c2564cac9194d35be0af8d6f27212f0ea918bc305a943163de87eea0cf185c81d4d6f878a085403781f92ab2026c7434d13a4a6099c90d4cc588963682010c02105c531a638184ba969f56bc79d472d96ae0d62256c4850dd5008601085bd0e5a12b45a78d9f218a1cb402e807d008638125abc6350ebe3f92010c05d0e5a00849d590c5095a367c1e58b5718d20fbc2ee85e9198a341c16c8d6e98d32bcc99d933096af12b4069805d0e5a4eac8628c6915e62d5c24286e898d3344c6344fa98f7e3ab2689c72d00ba) (ReplayFast.packedGroup 6 0x3460bb85af0022236c43f8821019a25944a6896e819f008c52084fd031e0f2c9e987e5079a0f3c28681ef08c6079c3ee855b06ca0ef40a3915522ca15742d084bf0a5e07ec0678a9f152a29dc23383f72122004446888e50b82200c50e40cf828e0f342938a9314ea0fdc84880cf08ca11ac4a9895e819f05dc2d781fb077a004446a88d711b621a445588212ae2539c066823f13de51bc4af401182ee0884498853d0fae0414ae288af118a033c06880108a5f08841e6898d132626244c091d70ff608040bb846707ee375c84888e511a2204429e80cf01a2041440595c489fb45548b28429040e0dde5dd898d069314844c9420787964f4c3f283cd079e14340f7846303ce1f742ad8365077a051c3a3915522ca1574103898d12ce260c4c989891302475c3fd859d08ce0fdc4ca878111da21ac47c86b512da28741b08348840f0c242ae82070a4e26bc53f859d154217d42f185f10bd6050c61193bf143a1c3c34a8376840f0f2c9e987e5079a0f3c28681ef08c6079c3ee855b22ca157454f89b1152a29dc10388e511a239fc6378a1688530d1c1fec8e914790d1e8b2893522aa25e20d1c3a903fe1ff42ae852706da2a247fd858b10fa21e45308a85106221d448f817703464f44214953680470d1c0118a40814b1a3c6b04023814a0ff425084fd0a5e008c29d89af0206146c4d8453b87fa029425084fd0a5e008c25f81390bb2308c39d8a68804700b401180290036299428e897a8a5f299428a8a5c8a03140453f851d1305140628a8519131913f61fe80a509420f341e780cb0a5e13f425f85150b3e2a84823853b142513f629783fd0196140427e8a828a030ff405284a10a021764337851d0d5e173c4c946af87fa0294250866d0a0119be54f8a7f0cdb050c332c73b1845176628f851b131a29fc2e7c1390a83083c0e2853f83ce05c229dc39d143914be1fe80a5094214042ce8a3d0a2a2922280c9af0a2a146c28e89a91362040c4b344a18942525c4d144a18942295227fc517147912864748447094221dc4d28217026e2a1ca2b44a1819623a4223855d079a0f3c25085a7208e28741ce899e8943032c1e683cf21fa52a45228781094256544d984fd092a4a0c8d2853b11a210dc26c8a1d125a1fdc3d644fd943a0e9c4e944a1947a11de3d883cf12f229343478137043d0d2e1e583cd079e0d2a223c51914790d2e99084fb2635040e1e7873b25b9029605281030a2e111c51e859706960294081851707fa067c01b80cb07a6223441484470a3e157401680230052006c2cb858b12f629b453187f102ee04fc0c94447814a0d1c40941938f02308c083870f0f5e24cc0928875020214fa081c347148102961a383fd079a02940c9810314fa165c2c58a6115222a141ee844514e60fdc3f991911516029caca895c888b1b1c5aa89b313d625741758a8a87bb0ea450e41038206219c50e419383260f7450e83a514a2274c1d4839b031e0f341e78445254a2862222c735080a130c51b84d9083b0f341e78423264510161e78938880310dc8bd43dd832602942cb834b943a0ea452a4193814a0ff42a0819f0846064c534873b0695041e1e583cf020d0d2e2c58597079e13cc08e8a1d14c605dc53687810aba07fc3fb8bc5056a27320c9c10313321502083d1f109f647da081c3cf020d02961a383fd079e029452081030a82067c2118a5d020f136c26184d9256e47dc19393108207063c1e683cf020e28741cd81031415041e0c783cd079e145450e839b1426040e82385a0814b0d1c2ae83cd079e02940818a89150a08048238591141a2a443c18e7b0fea0e8c9f6886f023a24b4611870f0f5d040e05284bf07fa0d2c081819f079e064c27d810722b1064e1e59153020f57f41d28a1c820712fc081810703420f2c1e683cf24b213ec92f4107832e12fc1e5810709f6064c27681a1238d064e27d84bf01120f2c01b842307a6220c44784050b9e175c9ed925d056e243a083c4bf07960f3c20e84ed020e068492d41078112065c0c98201079e140408383ab006e108cafe83d324d6220c9ed888f2261041e04485b1079e00dc21183d3110622244478913080a10042e785d70bb20f742228719100a442c083441d832e0f3c8e481a1856e57f2081c201097e15741e583cf0a82022401b842307a6220c444888f1176244c2028afb0802173c2eb866d0cde040c980843f28121c649888a690e6629b2081c2010b6212fc2ae84fb09fa128483d8101020606848f8882b09da23d498287f50e310d2e1e683cf1526411c2c88a1314ca2a841d180cb8a82108c0cf40a594920d2c1a38a1d014a29cc36389eb079a032c4ae8de705d22a2a065c6c705ce27aa052c3fd068e0d2c50e88a5014a28e436389e8814b1474100855d079e029406584470e6613cc20e847701b604fc4a244778e660f2c1e6845d22ba118c23287e50d5e1f7c3ba87cb0c761a244758a4c883b04fc4c040cb8196031c401820102ee15741e583cd083a48b4232845d1471107629a818f023a23cc611419f87960f3c8c784fb2329032e065854110060ee410081770b5e0b6c1748837102220b4472852f0cca375c0448033083a02c440b847c81970f2c1e784ff0a024c02052c535031e032c2d28803077208040bb85af097e15741e7873309e604740528837102220b4472819f1bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81a083c9790a3e2942014c011032629048d980288023041c520801102ee067a008c10700222294520819f0a2a040e0818a3c833f004452440298a3614744c940118022068caca89b3020e2904014801b251602f40c790fd148a28dc1fe819f1471068e51b81071482068c1108597097e00441a580a30aba293452a83fd0d1e091c50e434b8346041c5208a450b16088627f8a50834728dc0838a41002200a400d81a30b2e162c2cc80bd16aa28e452287b104422932123c1ff10022c4a110c3f706ce0d2a0d1ca3d0346268c0088029003628dc05e8a1d03fe2d54051855d147229344008221148a28146ed953314a908860838a410a6a0fdc2d3873508d9068e0838a41088e28dc008818f037e43f45228a3d06ee067e1e683cf092a0fdc26d9202820f041c0c7842922aa45946038978820f425400840cb89b2130c97840118022032c2de88a5033e032c081810702ef14744bc4107948200469e987dd079a0f3c1e5850d03ce156c8b280cb02ee149c54a87e503de118c51c9155020e2e1c0ef8963033e16f40089555136228dc1fb85a50e8213cc19192cd072251520bbc3cb27a61f941e683cf0a1a07bc231916522aa041c0ef87dd03ce156c0cf80cb0b7a264c4c489810ff655544b38a370402091c0bb846706122cd41c8878712e1067e065819f0442068c8aa83470693148c1a44347a1d2260a110c5150a362a020d1ca7d0a422a3a0cfc0cb22ca290428a8a3c832716f42fa85e30be217ac2808a7d0a462612083c0cb00220f3c19583291846372c874898322aa041c53e40d181b6118a065c0d11492032c1a381930196162c2cb85990bea178c2f885eb079a068c50e8a55033e45943bc89851356298454284450eaa0ea453989fb07ee0d7c966419f8b2e032c1e78a55143a16642f185f107960f340cf8b87146e258c35592608347165c008870f0e760c9452a8193143a032c2c585990aba0f2c1e683cf0fee067c5c393d30a1a258c3ee81e7072228dc930868908ee1e54214419f8bea178c2f885eb130a26ac0d18a8e832700441e7832b065213ca067c6590ef9032e008822101960f3c19592dc819708840b1858b0b2e12fc2ae84a1019e032c0cf8a6d14c600dc0bb8a1d0fee04fc8998192819f12841ee84a10bc617c406786a3136611ac1b28a1d075229ea068ca4901a228f2083c5e30be22974adf80ce81a3034400884fd0942034428b8a51002213f4068822109b2130c29784c309b2136c1e78107065e1014988841d07b9041e1e683cf2406450c083842307bb0f74536452f80220f3c39a8f390efa4bc46e58405083a49b419189f925120cfc96144fd879e0ca41958dca81a303441a3d1551481034606891651481034651e80d1068e2a3a068c52512f1004600880d1149100460088a37019e1a2406884f9079e145428e88a512f228f433684fd0f824b7227ec9a30402157452a85a50fea0f7429a8a051796047433244778f5a1e0c3c08a0e814b080405240cf819e0f2c1e7834b084646c427d91a081a328dc00880cf01a10d9e3478a5481a303441b3846b079e11dc27e87b1147a108c7b144fd9bb629141fb895716aa28e223bc0d100220d9c23585e30be20d2c35187c11bb6291451e846d879a0f3c24a84d926450346008836708d6165c2c587b112ae2d545228a55149a034451c40cf886e1084067446bab2a255a1bbc3fd134628e4a4b89b308ee29521b3c36714721b1c4d989e905d629321b3c0110aba0d9c29a858b1bb643f44d181fd014e033c5028a3d14aa0e8c3c18bed080a20c4387842112661eca1b3c011148a0fdc06780a913910d9605380cf07ee2912110c221040e28dc2c584bf2b2a26cc52283fd1472255c1fb80a7019d088610385970b161ec451b8a4514aa2934347834b07ee28e43638b5513d20bac4ab4207888e25e2068c3f70d1e0d2a067c3cb079a0f3c8ce84fb234900460088a36814b11b435888ea804743a453f4011879629049e987e5079a0f3c28681ef08c6079c3ee855b06ca0ef40a3915522ca2e1c011855d019e02943ff80d1040e14bc0c781fb0b4a088454f8a9514ee2a942388dd707ee239484888d1002108860c783cd079e156c184852714ea2a6c3588f3d0e9503468aa916506ed02960678a4122aa45942fa85e3079e034411087b1014a259c4c789950b321a3c4c187451ac102968b283fd0f6217d42f183cf097e14943a28aa7014a2a92110d155292e165c4b38bbb1351034652080cf00460c240688bbb0a7629040118309019e03445dd83cb079e14340ef85cb028e0d948b2855d044211ac0fd8465077a0f341fb90910022236c43f84fd06ce25ba27ecaa7154a0f743f940d1831e0f2c9e987e5079a0f3c28681ef08c6079c3ee855b06ca0ef43a3915522ca1574016801b132626244c0898f0ff21ac447d897107220e5c3f989950b2e1f144c181451b95033e1e58a4127a61f941e683cf0a1a07bc23181e70fba156c1b283bd03be051c8aa9165170e008c2ae84fd019e172caca8465068e14f44c18989130225142cb81fd01a114f652083cb079e14340ef80cf068e172c2329595004613f41b283bd028e45548b28b870aba07ec110846b01a214ee2cb8a3c88d70f2c1e7850d03ce0f349e987dd0ab62912068c3cd07ee4244068422187964f4c3f283cd079e14340f784631471) (ReplayFast.packedGroup 6 0x4b7a2f6c42f1b6d0d0e23283428bd7108c45845e38b7225622e0c03d15ed08b601e822c8b4f1af461c459b806a2ed22b8c60b17010c462da876682af055c188456f890245c229dc09321dd103635f840c80ef01dc7aa44ff80ee43b227ec07721cd128603b8fd0892b01dc819446d80ee4172234c0772009119e03b8f9a882701dc78443f780ee43c21d1c07721810e7e03b90e2871b01dc87a42dd80ee428a161c011057e14bca3c404d8b5e013213fc3a31795082e105881e841b15c49ae419f806a3572083cabf1da1009e1af8c80803314bc161819f04fe00641c680270be60b7416d89510942289c3198a1f082628846e281071449067e13f8019071a14bc0cf8633041a25220cfc38d003217cc01384131b8a067c2978225044e272c4e789d707ee4a64160928084ff09fc23689de84ff067c113852f058609fc11192230bca17cc35385f4858708a4113838d28c619b20cfc0190452089c1c69463033e11a423294ab092a0b0c1cc839f0c6613f2161c19f00320e34234846529560b0c5138a1f0c66119c51044fd942228242338a06892b272c00c838d08d21194a5589d9033e11c423389df0c66273a236c52f05d2270a234c5eb0b8208a4113838d28c611a424a819f003208a4113838d28c6009c2f9859b0c66104c6e28a030a5e0e6450f8a27144248445124469833e00641148227071a518c29780270be627044ef859b0c6627644e784131396371490889d6877f036c9b8439f942a281c2388a10858728ac50f8471144d067e23683bf08d20e7c2508a27033e0b0c4b944a1871a006429780270be652ac2408a1f08ca104c5108dc5144a22a42b393dd144511b6234895107322522234c229044e0e34a31894f077e28021cfc019071a14bc15f9497155e067c1618aab0a4e27c2161c38d0452088c39a8332833f00641148223026e0cc200cc19f00320b0c4cb419f8452089c1c69463003213f44d041478bca17b432f4019873e08a4113838d28c6009c00c8147129213fc2d34147828e08a4113838d28c614bc2fb802b004e17cc514846d1382270c4e584fd15e6273c20984691046566c24389d10aba16346e689d709761f041fb88a9033e4c1a234c9cb0452089c1c69463138214bc2f285f30d4e277ca6e846913ae15bc454446d871a28a4114822728c6128450084fd08d90efe173852e873f14bc17380e90452089c1c694631402009c00c80bb0942270a161ca2908d9051e0a382c305320a5c2f142c38a5e27641618949138626e417489df00ea17dc2f285f30bda25ac29389e10cb23d22161c52f041b0b9c4e14175937214ba0a3c39f13b20e7c2f885ad0452089c1c694630a5e0efc11289c3132e13f4106880302ea49d494682c3028e076c43e83c9067e14ec4df45f1873e08a4113838d28c627021cfc229044e0e34a318665044e088c2f8839f244628a422345f18a5e0b6c4d044a1873e11b21c6c52f0bd60e3413f84a1044e296c2f892a0871b0e34336c5eb0ccb14bc16d8a008be3089c11185eb094214bc13f82af24450e361c685f08beb0abc950438d8452089c1c6817f145117c6250846d0bd5128652985eb0452089c1d383ab09424afc4d045eb8bee17942f985ed19a9178e2978223044a089c91182c12435176603b90868b9f08a411292e08b830b7c29745a7817611b229ec969169a26da29dc229044a35c42fb85e50be617b45a692e1124514be4f3852f044a089c9c793c512c2254417a89488a5f286c4f382ff0a5d051e1148225028e0d141a989be8a5f292c28bc225044e4f12280c3b3178513fe4a8894f0736251a27ec4fd132e0e6c4e044fd87320e944ce44a1938628cc1d08a00892b277c5158399142911de672925488db088c113844708d7454414d9222888f0a5c156916c888b1e343e64429827e0cda0afc01101b60f0c0af875f06ae2a74551841d812203ea202c2130b32071a1fec7b50fa61eca1eec62f04ee51221e7c391071a1a0c31e43cd837e0254a5c43cb8dba4082166ce5b059a30c21bbc6250c06098c323436780221e4c3cb91a286cb4bf43554201840215ec23980a7103d0d2e2ad85550f1a16a21a4cc891d622b221a3c6110d45091e4478dc084431f7c3e642078eaa0d620d1c7150e2232d20cfc42f099a46aa0c9ce79230d05de3ee87cc828b516c7c3410788ce4842081cbcd1bf900b65e686e48053034c372402381b230e200dc4870dcd00461e583cd079e004400d8b8727a614348b291550fba077c2e38553004600a41a384ef09e200b43a0832d065e26b4081896325a249043078a1d074e243a081c023003645548b289950a4e2a9a016c3cf0022008c00d9155005246dc1a340298046006c8aa91650691008e1e583cf003614340ef80110b8e45548b2898d153e149401184ef00521d04550402980220f3c00d9155079614340ef93d30b8e26348b28a9f0a4a008c27784f1064e047438783cd0fba154c0f3879d0fe2472c4d689af065a07ec1c89174803700a4008801b19062922014ca41003600441e785150a3600a49548a808053290428a8103003700440148107151250640088107143a17c42f585e30bea26141e683cf1356006c25f84ef09e246cc5478741065e0cb4193836d15220ea496692ad25a248e45b792ce8037041c008802d00360f3c53e81452415041e00881072366)) (q (ReplayFast.packedGroup 6 0x221440483f3009a182c28a964502c90fce30590b300ba0fcc30f936702c9013676584e50c161c3c4448913111a20a4441885f0076168c8558b8920561bcc346804d167e2c324b0d2e31092222c307803b0a2a505478a811b12c23c8420c853921b525862dd85b703da00e47c685151c96046c25f84e50832400c86f495d84f25242413c4cd0c023a9c44688891052244c2d1c4e5007604740f680390b6a16dc24993971afe13cc2d1451583da00e43f3882712c213ec28a85bf0ef207b401c8e9703e616d42dc81e512f114562da85b912e63d744ae84bf12ca145428c8c9f12f62e924aec1ed00721f9c4ae84ed0ef216d42dc897d827e25d24b9c1f30b6a16e40f2811d09b625cc4ae873b12f305c44ba495d8b6a16e464f8e3d12f225724b9c11d09e625f2439c51f1619209e41381650c0201547b2897313163e441dd803b10e5262e1318e4a90e70f5c44288091d2a414a413c5bb196642944b985bb196621cc78080370b6a122c24480e90d961b8485c82b5086e24f4661888d214220745d8882692e707b401c8965098625ca4b0c5b50b72391c2dc85b512c225d44b081e503e605c42da85b9027e327a4c4c5b9027e3a8a4b0c9790b721f9c3bc89610e7638e24c2c05b04ee52b246cc3a911b125e60f6803903e616d40f287e70b6e56d44bc4983a78e4eda056c197056e02b24c0c0eb164d25f62da85b90fce25f241ec627107925f63bc8c9e92f707b401c85b50b6e1cd48824979a88e167a4b9c5bf215525c63468f8092df12fc725496d9b5a0bbc23e496b809a2cfa461c4fb118525a60f680391f423a5c7964967a1162e24813496583da00e426d84d91eea130c74b911092c735dc4b0c5150a462e8a4afcde50a3a2e424aec51d17410d060f987e706460d024acc94b0bf1255e0f68bb9007125565a18d7e92a32e247f8494f83da2d1401c494d857610dc60449238c2e248a4a4cb89209108be7d084fb045d251e7d096371e590fce2dc85bb07e525160b5803b26c524ee0b5945087e718b41f949359f4642aa499cc17005d24c601d8a5e925b13ec9ec43fb9ef23ecc7c88edf1f4224f427d83fa924719ec3e186a48ac31bc437985611f411f86334866b1f2e2ec47be45698b7216dc8188fa3219115962dc85b7208a3e8c88445638d925324971456197123e02280d031206a10fc81541ed83da15842da8e2483db15940f685010ac615842ae85b70ad21f840a1873b09ed14062b081ed0b7216d451f41ed8ac215740f685b70a0215923f0d57b1d1d157e00e807a8a031f84280855e8fc307cc0f294f08acb15942b08c268acb15842db85651c4515a62b085b50b6e157c73e8e890ad239ba2b1c5610aba1f842da85b907661f3439a8bae8abf158c2ba855f1d05158e73985631cd9247648e8c450ac630fa48ec5650afa3a0a487c90f0aee34e2487cc3f0abe30ea2b6c5ef0bc21a9a2b0c56d083e15822b6cf93121d15862b085b50b7610ac80a45618ada1fac374841f0b7616dc2b0840f0b6a10d45c18f068adb107c2dd85b70ac2103c21990db08561b848614561923a179c2f785f30f0e15b42db85790ac2395248fc0131eb115b648e85e70be617bc3c385b50b6e393c2b68e5a923b243c219841f21b5243e2db85bb27fa10cc21a8f2091f70f042da878f0c6123e62c68df48d7f1f9436186bf11eb1ce43bc4157a566092c70782370472055c479c7b110ed23b62bc88d88e731ce439485f891d704a432c89c50f0523a66f8807e893f0404267849e91cf19644be48e592aa14ba46dc2172b5d235e3a987788a7b08a4112853c8a7f083ca4f81390a7d023604693651f7d23560f581e31d79052e0a5891d131523460328bac89571cac25584ee9173027c34282909163038c01748af98e60bcc06c8ac691570abc2168c08824b00040058124860b0a6c1828d4a915313a4a2048a78b16171c0ef953a914b18bc1128613270e408434185f88c9718bc13b865e8c93192c2e686488c6318c4755417d8c4e014c16083e726de3bca008c01102f921fe008903a90f30044833472580221c92339c0110ce521de008952690eb004468c41dd80220772437c011172d21ae0088a708aaf00442ab475780221d5a3c8c0110f21219e00888b8830b00440c2469d80221a720c4c011031120de0088e869063004470c482d802253e2415c01129ed208e0088be6904300445f4481f80223d0240cc0111f31205e0088fda90270044a61481180222c22405c011171d20160088d2a9007004457e4801802253ea3ffc011154505e600881788ffb004447347fb802220623fcc011179d1fd600895868fe70044ac447d78022562a3e9c0112af11ed600894cc825f004409747b380224f923d8c01128591ebe0088ed48f5b0044a84479580224fc23c3c01128fd1e0e008945c8f0300449dd476780224e7a3a5c01112751d1e008940e8e3300449d4471580224fea11ec0110479056e008815a8e2300449af46ad80221ab2363c01126a900be008802e8bf300442fc43fd87523feca6783fc8d6b1ad414b916e8d6b489c14d91568cdb19b49a746b180220f1460b8cdb2a791abe9bd8cd119ce41fa347cdd3014119be3838547097919b615682af237d199611182251c0918ce78a8037289514162828da68bef00dc1e945f583de04dc0b8435b845208941ad45f18c0e) (q (ReplayFast.packedGroup 6 0x40426789452099013601d8085099e021c4b283d3111a212c29c83f5009a01444b08f27274a57bc7dc4087809a16ec0288cb30a2a02c486f90bd0832021a058c0850202133c028803b0a2a07b401c80b1085a10bc20c90db1e0e25748688979031e2034abe40b1810a133c01d83d3111a20a4058965920b102c601d8085099e0f4c44688290b760144659965920a6021e04284cf00760f4c44188bb111e201c28a84fb087e049424f4085809a16ec0288cb3007614540f680390162021430394151106223c04380ff0b7e42ac864843f0cd2100c007906309b624ea07fc0870076145404294151106013405890df222203fc4a44087807614540429415111a207402683f50a72021c24b85ed1e4d021e29c8bb1007614540429415111a20740f680390b7e402c2f68f0e810b01340f68039010a258404385bf1f264422042c04d016202148888b89209203fc441888081ff03fc28a804d0b76014465990bd087e201c42f888f200204947f681690615021602680b10b760144659851503da00e42df90ab221210fc0d18883100e223c0928085032240da092c5d70baa04920d1c1ed00721f0402680b100760f4c25f8956832303fc2dd8051196642ac28a880710be40041858fd902d30cf41ee408783da021c01c40b18a2a07b401c842d08322594043c9610b7e4322026c5150346013420c8965010e15a2026c04d0c1600ec27283d7110a22cc446884b1106223c40385bb00a232cc1f9825d0a2a11942db8085010e15948158f8d0c2215a40b48501200202c47e082270cf618bc2fc86ed161a1d8c32e95ef0d963e0423e82ef1255021644788070b76014465985150b7216dc11483091f4615948558f8d0c2215a40b4900101623f6433d83dd0c5e0c4c2fc404d8c1600ec27283d71106223c2dd8051196616e42db80850346013404381690a723eba0b4c51508ca16e42db85691b82140421f8934810f182c01d84e507ae2224489888310be2234379868d01fe05a458683bd12d50136042860b007613941eb888912262234414888310be07b402686f30d1a03fc492830d0e4207ec331404d8346182c01d84e507ae22244898883111e201c2dd8051196614540588bb10ad219a404387210baa013421f8125880600241f140878346021427281ed00721e9c4b3894f031e070c8038930810b182c01d84e507ae223442580510436021c09280850486068c0c842438c1600ec27283d71112244c02887212bde15820c8c5bb196614543d3896703222ec42b485f1043b57bc7c841919efa0c747f84085843a182c01d84e507ae2224489888d1052220c42f83f30a2a16ac379868d01fe05a44928345061a1c840fd83bd04860644a698633010a21c20d1c60b007613941eb888311761bc46c98873093d0496043860b007613941eb888912262234414888310be1c3c2dd8051196614542d1804d0be220f41ee833d1e1615a45d880b192a2402a043c60b007613941eb8887121a223440e83f3010e4ecc15482fd016101461f9803b02ca25c4a8c8887121a01445d88f930a72049413486010a2a3fd477b81a320e5049602885391f260fd428a803b02ca25c4a8c8887121a18040068125226e3c9c24b81a38da24eca092c165001a209c3b480511f26145401d816512e2546444288090c021b343208b0d0da21bcc2b240518a2a00ec0b289712a32221440486010d9a25cc02890db0da21904092800d0ed2437a092c16504ce0fca028c7eb0a2a11944b986e3007605944b89519110e24344428809111a20a430086cd07e604740f680390b6a16e402881250c820dcc02a821d04c63ecc3f0869703463ee426d8ac50b7e251a1b9c97300a204943f5851508ca1b8c4b885bb0981049628a803b02ca25c4a8c88851012220c40386cd07e61b4431f8fb306ee0154006843f226e0f8c58680090bae0dca028c515007605944b89519110a22cc44688291106201c36683f30dae099c02a805109b610fc1f1847d024a03a40b1945292e70fcc12e899112e605941f98267007605944b895191112244c0068fb90ac23c724b9c1650a2a00ec4b89519110a2024366864292e3059430086cd07e6097401d8515085a10bc20c84db07ae2214404896521b63c1ca48864312f1259628a842f085a3e4c29c8f2092c316dc2dd91371f1a437a1f9c03b0a2a07b401c85b50b6e0fcca0a896102ca1804a8c8f1507ae10647f084bf09ca167c29c90db0f82437a4b0c3f312c2259444043f392c2221440483f312e21d8c4b9816512cb25e413c896492f3145420c842d0b6e16ec7d98f8d1f2d25c64b285150b6a16e42dd897500ea3a724b2c5150b6a16ec64c43f387e625943b1897912e209e408e81f30b6a16e40f2817116a125e644288090a2a059436686012c852596442880912ca05944b9c6cd286125c644688291106201c4b0803b023a07b401c8fb90b7e3e84267894702c616ec6598f910b6a16e45a8892d04ee3de24b2c3f3111a20a44b0803b03da00e44b88fb90b7e3e84b2c8f8487e725941f9897184f2325a41ecfcd17623ef21f9c96512c2221440483f3009a182c441856112e63ecc3f0897104ee3de410e883c92e325842b08b0d0ec6182c38788891226223441485b50b72168c7d08b511712058c4b8497392c2201c28a85b70b763e347cb843f20023de413b8ca492cb) (ReplayFast.packedGroup 6 0x1d463a88dec8fc31cbc33d828f2a7e007463d87e10d521e3c35385dd0cae013c13d822f04b51f8639795410cf60ac437e83c705561f843a886a68fc3359c16f8e168f6705a42fc47af803219643d6c77b0efa185c40c478b8032193c30881e50bf11d46308861722b61dac8af472f98e6361c3a883cf81260a3400c803f00d6200c39783ce8ea3361c3a3c0931ead1cbe18a802e8dfb1bf4155829905660ac491092452a82453a390c82b01011c0e37e826b04ca09c490d898524a51bf691c8297055e0ab494892d52a8245fa371c711104902d605a959e8da32b4c568836115c51b36a79851a8d932f3409241f583c607d407d46b18cd258f234bc11102c11a361db83368ce32a3455c8b9e8a1b1ab42864663852e44ea32ec2290ffe1b1c08880808c8300d47664633919614a2318c75327cd186e5e683b48bdb52c4608862b0cc1175e1e38da886cf0f041b380848a37342c681851b1a0d16fe0c1802e8b77348c60945b98a1254122dbc2390d5516d624293848b57350c73545a3841e01a43f9808101aa03bc3da81c68ad30f0c0a980808acb0f14107936b00e620aa2b1c12d02760b0a2b0c21501b2020229cc13f0e760cecaf7877c8a2b0a140c394d726ed1406269852a8983085c653449f8c1e1b2224cc06300be020224bc4e91f69124e30086232b920bc4320448f8086186a221c60b124d0fee3978878862718bc1ee87af0bf21d6404242b981f203c40a9947701021fec15c83130fe6026c0c643f3813602021f2c73b019d0f8e3a283e30df61bf436f808487c72cbc3a2400d801a23421e9c00d2a0d0f2e00688a4877700343184373801a0f2a1a6c00d0d610d16006904e868300348474339801a31a2192c00d218900460068010862700341a6430d801a29ba0bdc00d02f50c2e0068bd085fb003455e42b9801a19c2154c00d192909be0068e8a840700341014269801a1c0a121c00d204108be00691ae843b00349ce421b801a315a0fdc00d1d4107e600694e2836b00340da41f7801a1eca0f9c00d2ab107b600687ac83cb0034a7241a3801a4faa0cec00d275d0646006878a82d30034a224165801a3b0a092c00d0e8d042e006938681ff00349cc40b1801a4f82057c00d26f1021e006810a810b00343f74081801a07e202ac6590e6a35943ee8751103e1f2a028c00d11a20fba026cc53123900e61c0830f14d500362dd81ed00721454026800d014600dc0578cb300aa020434480851e5a3e4474b85f100a250547cb83fb11062ec44c2936d1ab63df2042c04d001a57bc057408180aa16ec026800d015e32cc0f680390fce020474b8085221242e47d984c309f609e419790730ef244dc1a0876d1311021602a85bb009a00340578cb30a2a10bc01b85b71f1a02140288f9112d23e5c1e984fb011210fc4418807111e0f7c2e98402810b013400680af0102010413c8c6c810316ec026800d015e32cc28a842f014611940fb81e50b6e3d347b78f8d01f63d4c21f898080ab003428a842f006e183c1ea888d10960ab4495400d809a003402a90551db1015602685150b7614e402a8cb301023d4c7a68419087e021408d8dfb111a221442588b312da24aa042c04d2bde3cb2040c1ed007216dc2da84bf107d015625f804d03da00e42da85b7107e0ce2028c04d098625a2006c1ed0072014429c80550c1e00f40428e97010205944c58e4b2afa003413788891226418c83c8c4b10b502062dd8cb303da00e429c8055010a3a5c01e803f0fd6392cabe888310be0204855825f1f92089402d83dd130a0cf453c80872055020602a803d2afa220c42f880703da00e429c80851d2e020486480b1125a3f32058c1ed00723a5c29c90c9007e1fac112805b07ba261419e8a792062021e08689328103015401e957d1106223c40381ed007214e404281bf007e145420c843f2002370404095751f79020628a841900aa00f4abe843f110a22cc29c80850fd607dc4c2937703da00e40df803f0a2a02040748dad08f90216307804d0a2a16ec19c8f53196610640428f4c80ab013402a86010c0e182c0b280871e5a25747b7408783da00e40df808704f25244488408783da00e47d990d11f71015629c804d0a2a07b401c808702ca0ce41dd86cd1d2e25e47cb83d11106201c0588055087e08bc1ef40b1810e059402683bb12f20f4444288090d9a3c8c7c240878b7632cc29c803f009a14543f5808707ba261419e80b112f23e447cb8f2d12d20f4421f888310be223c53c8dc11f023df40868093106d02c613b9400810f16ec65980b1010e0872058d5ef1ef1021e29c95ef0a2a25e47cb83d127864002028c04d03da00e40f987e70b763b6474b8f0f00a23b7c24c8cb31dee0cbc1918f011e4e0d5c77883dd1dca0cfc4614051809a14542db85bb0c1e01447908f8d091e3c1c65984191e0202162b188530d9210fc44288b312d9014601e860f03da00e40268ed91d2e3c3c28a85b50b6e10b4a0f885311120ae44898efd172607044aa8f26809b0214267808717623e4c29c8965009a214c0ce84431e4101360268085099e00ec043896507a6220c9b685391f262ec424985bb00a232cc7be83fb1f663b7c6a582bf130901360268085099e00ec043896507a6220c45d8101126214e42dd805119660c9405881971de20f9478040b1809a0cac0438965010a)))) (q (q (ReplayFast.packedGroup 6 0x3ac03e954308d64dec3d78acb05da2c120cec12924a611ac03e82c9058e4544799867b078a00dc0ce924d05de0ddc9248623088e118c04f8d9b05562c540558435157649442c9841719d6323c58c4447806e43cc3658703087f4dec6d24377806e180433d80192bf218e40338f432496369421e808907aa48e44418885111e202420185d30e06191c365876b24ae185c22342ab85ee02a4381419d8c021b5c075842f1e2a221440488b308fa10f40ce963f00ce49220cec43d04ba00849bd87ae825301f41558297055e0ab40949199254206743a58377250a097c21f478b8fbe006401f80f300d6200c4088390887f4a14a9182bf01ea32cc98693031de6214444b9001087d0dde03e874b055e0aac14b812925420ab41bb9198887f4dec98443778592036404983c5007e016c079883703ee07cc8fe930f087e09ac96a419d855e0aac094807d057e4c54136819d2a464a143a580d905aa034c3b1878b109a23fc1bb478b9de632c4981474b82520aac157829725420ab43a39198833b067415782ab052e04a4950807d055a466416482c7262a180c1368093078a00fc02d883701e603f40fb81f323fa4c3c061818f099e131a21fc4cf1c950d3657a820f0699067615782ab02520ab48cc8297254201f4163931504da0f14060819d202e47f20cec093033a06cc03181f6825301f400c843f0cf6229435e81291baa1d2c308878b270207a442747b385de22bc64342ef85da0bbc580478b8dc218446ea86bd0cf60f1400c83128e9710fc09480931ebe230a20bc61716b10dce30b83730d550a766f182f31631073e107936a825301f445286bd087e19ec15682ab00321d2ca37906d2702548c8b1828503d2097c09486110dc21e2c0f285f90c5618b40e78417053a2b2c1798c8a82530aac156874b22c6097c03e88a52a4610fc33d906d0d7a0afc8cb86030c4a1b2c32288ff109a3bcc8c78f3b0c6a04a23a5c07d114a10fc33d83c500321ecc308862f0bf21aac3a580ff0eb20f72488c6110cf618bc2fc81f90dc20f7413b83130cc20a4ca3b954c8f67229415682ab00fa465c3d988c321fe217c8c748c3914a523c03e47b385560ab48cb826d00fa229435e843f0cf60f1400c88c30f3a523c1b9919b0f66093c3c3826912364652468cbdb0f0d1ece136823a86e71a841b987b70f65230e15582ad232e229415582ad087e19ec8bf803d04da1b2c355861723361dac70394e10c91229621f867b00fa43cc06c88a5110d21c643886a4914b229421f807d21e6230c35480931baa0f1400c80f310061b1c1a28111287d230e1648093078a006401f80f300b64eac41b87110689229621f867b1b922292438c3c5059218bc43848a580fa43cc06c843f0cf6221c15582ad232e01f487980d91942093c30182ad055600648bf803d0d521e742b6887923361dac7038847122613643914887a5da0b52439c6a510e3196c429c8190249138e1e58778888f1a944c38bdb0bf110fe14b82ab00fa20bc2238f172532214ca4a93c500ce4a5c42f8dd90dc2138c21f8b1705e6378242fc6cb10b700f4307826d16f1214e03e90f320364bb4a4c484f83ca17e431581fb0d5520fe3088dbb08d520f60d18078901b0a64159922a8f5f492c21f92488e5f0eac6f747038c023cda235c46b05320ac48a546fda4a60ac48ad415f8c023cd478a412983f63ab203ec12911721cbc03e924b0dfa1c0c3d793f90c7a03d41df85e7249a3cec0af92488f5f04a403e872f22a222e46d283cf9bbe0b6c6b4407d855e1bf409488b90e5e1c0c03e954127f218f407a9309077e179c9868f3b2606057e21f83cf02bd01f615682af0dfa04a439791992a7e19ec00a801d012e026c14787af00fa2034413c6db0f152036157872f055a466409487af0fff18446dd407d98f601f437087e7842a03ea3d7c1290e5e0ab445c86fd0e06465c3018c7304f641043658de700ce463cb1f890910964b8a37ec1290e8e435439787e705c604a437e8f332a7e19ec04d828f0f5e034c427878b0ee2494a3f3c1290e8e1cbc09482af055a435417186fd233254fc33d809b051e1ebc069884f0f161dc48cb429da322463c21f919282bf31dc6454129a4d204a4397922318e61bf403a815f130a486c16090410cb2091e6ac8b7306da35ca0afc1290e5e488c14d915124d203d492680f3053a4954639870324a609ec820824702be3d0a123d2491ca6091c78b924a82bf019c0af8f76848f10643009645087e091c47f4129a4d21cbc0948c730e0601d482086592b2a25bc5ff4129855e1cbc14b92a1088e31cc37e801924d203d482087ff0252444c3f347ff852e4a7c3b88d7305b637b23fdcfd50dd11f9e35c86b7103e1aaa397c01905560a64158872f22961f9c63987fb208203d488988ea8ff731cc14c82ab0e5e3dec159922b0dfa0f1c00c80d30ff61ffc406881d83f2090c199480d8dc2489c32786110bf2377c33c841924491ffe30890b50cb51fee06987e705320aac39782b1229603d437490408fdf1ce416546f78cb23a3437b87eb82d2096a3f3c6fd078e4e223f0c203017d1cbe00c872f2bce19ec14787e10fce1fac3c786a11032021407f86b9103d1fae35586110f591f9e3f0872f0cf60a3ca9f809b05560ac4aa095e70dfa0f1c00c80d318e61e2c13d87510d5607943c781690f0d) (q (ReplayFast.packedGroup 6 0x1f465043ab878a1c442b0437790461f3a159c3ab17350ac600c823d06ed08166fe87e501a61b1436088f480cb01942dc407d806257bc03e87af0562081466c88b9079d0ac603e82b30f5e0ac48dd8533078e11dc3b8872f1bd911de102904087430d0435543238d8e1f5c05042998dfa1dc43b69316848b083c0e2407d840a49a43d7829900fa204401882730c8e189423b82050472097403a90410d961e2424286010c8a23fc426824505b60b046ef916d084602ac21a929918364a7433c861d1f1909166ac8b7306be091203ec20500fa49a2123c24705b61e2a176c0370e050a6601882730f5e081412e801905320ac4934807d208245cc8b084770d9618941e386010c8a241448982ed1002200c60942ed85da3d1c406832f0646371c8bb916907421dac379871a80fb00c413982050cf60a3c59b953f0136252c03e8097004a0074af38239003201d482086b9031203e404086ab02c21d6c0fd43cf89260f3a408d19705364a7a406c2f728723ab23d7c7af040a49a23d7c0f50f1308140188239003241044758cee8c431aac3c485f88b7728d46ef42ed8b76111a102c0310472006417886210dca00c43d7880d003208e41788dfd05aa0b4404b95230c42123417682051b99203600c823905e237f411b8f6b10ed19c633882f50f1518863d78019006208e417882d505a207a4728823710ee0c5433d86208f6738f44f68c2a8f5f09cc018479f956a0bcc3c5d63317211dde39c875190321dda3a5c0ab01522aea059c0d905aa013c059472f9faa568a37ed2d70ed24b4a33ac341064a1aaa17bc3930f2e01f2176c2ed05e60bdc6fb4647a4ea0a6c8b146219e7a1aaa0afc6c502bd174e00c81e903c2205c0e245338a660acc158918a88ef11dc14c82b122d516f611f800703f20d3c1a085f88a6745fc15a92d489273f0c15a8fca88ef45fc14d929086ef1cd43e5434d809e0bc2183c18301010bc606989c50f610aae143807d803208e44ac4031855600c41bb897f00f90bbe58a82f31bbd08ee177823a85930964415815b010101f601882ab06ee024c01f807d017d04a600f883680fb01f4094803105560ddc04980d928de3fe416a878b194104a6018803f05560ddc049807d00320b1c164805b02520d34a9e4129855601f49ea82ab02520c1c17a82f110c609dc6434307860e04a403e8ca11bd601d41258ba71b660d7c91c4307855604a41598deb078e4912155c03100fa0aac81f946f060d11ae90682d0855700c403e82ab007e03d47af8fad011e305ca0b879e868b07a40f081c8855700c403e83450d7a305c7ab949501e60aaa1a2c03100fa1e7c60b8f57182e00fc41b83c501e652646ea834503060444a1f86a8888f111c3978c1a888f0e9c1d28c36887f06ec0d7808086ef04a44068476860f036480d888685db2ca417a8b0285571af460b803f106e0f1400c834502b60f74374415f8fca013c069867528261c943bb40318252057c79982ab0dc21bf400c807d078a11ac33d803128de0dcc176915f0bfe43fc8a9862322a21b2c07482bf06ee0974322914f12120f1c42e830686ef04a40af82ab05da3ccc37086fd22a2453c13883c7190d0bb6094815f1e660aac37086fd00fa00c487f82b12492188c24286cb08d610fc01b8ddf05da1c0a155c07d02523ccc235867b006203640af844700b603e41bb915100320aac1e286a70ada1aa430b8ca100e2092c8a783c70ea23594199833b0fba021c3c0437782523ccc235801900fa00c406c844705560ddc37e447d9c4e0bd46ef44478f3e0b521bbc12908d601f4164815f006203e415880d91e660f1400c8377088e118c354809f286e366c0c58ca1153a50fc08886c6888f04a4158807d1e6611ac018815f06ee492416480370c02036421f83d5110a20242498ca10032093c0ce8c8486ef57e40108da500ea092c5ce8dab24720d7c6ef415f806204a42358f3300fa0f1400c815f06ee1af4488946e86ef04a4799883f02bf00c403e80d901f6084409486fd02be45448ab86d7291e30cc1d28dea82bf0ddc03e803128de04a4158924d0dfa03a436b8601085e3c5444288b308fa10f4033815e86ef04a437e82b1249a00c407486d7056204a43008037085e3c54650888504ba202445987032c8a11f430f9249087a3cea0afd2490c46057c1389238806304a479980310c2211ac33d807d078a0ddc35e85d3003218bc40e85f886ef04a4799883f006106761e2844680630ddc094819d0562456c799846b0cf601f415f86010062548c8a48eb521e61894365906d0c8a23fc4268ef322a64ef479d848b11f61aaa018c129033a0ac48ad8f3306ee1804235867b00fa0f1400c864722a643cc36582ef2c7e23fc483880711160dcc8af8031087a4da4310403182520674158801900fa0f14799846b0cf60ddc32390f306e6457c365915b0c02454c177963f120e2334445805b091616f430084d90ed20f5c299803121f1191e1bb8129033a0ac48ad8f3308d619ec03e83c5003235bc8a783c721e60dcc8af8ec70ed637b21bbc37700f9111e1218878833b111c03e819d02523ccc235867b21e6174e9c0906d03d2209c3d944478252067490d92530c4a344c03e952322a2111c2354377a91e43ca155c6110cf621c20cec1291e66067430882ab0dc2192a155c19d04ee00840949151249a) (ReplayFast.packedGroup 6 0x435caca866300ea3ab479d86f30fd207c451646f3869a084486b866301a61ba452d880100e203c4aca806b00ea00e401886c10e2a1b1430b86f3075a5342379c0a117fe1c0c7c646c58d5636f433c80a08d830d343318b328d0302dc52d882c852f579c14b466380720d3403580311dda0ab613d877b0fd21bda14dc419234d0a5e156829705360c02156cf7b055a3b9a16dc52f05b6286a322c3410d490b7e29782df0c890e1e34183868c8b14bc16d8a2a8c3b1e64808431d863a0e540c3818310090b6629782df05b226f22dcc6730dca013c35b87768b4f007430e45598ab21da48444387870e0a3a2acc5b9052e0ab48b94533872a0ed21fdc03924d10fbe10881c6869b00e482040a987de1efc0b24039815200e41a6949504750fbe35e82bf0a5e0f141e9c69f0d421efc1e5c2f501090d8e02f82588253007409440a98152522c1a6434f8d7a0f140188363156e51b4021844905aa51bc0f083d2869b00e465042f38eaa3592177c2bf0a5e0f1404282d505ea18dc12c42018d7a0afc29783c510320212054c031079619ec01c83c504020ebc3df8e9b003a02a43d18dbb179a0bcc2ee82ef1ca102a615f852f078a1af435080a920d90bce01883af1d3600546368025003a50dc1e587bf0f8e15641d987c3078a2f34728808502d209641a7875f0eb20cdc25e84ef1065080610080390475080675686a900620f2c01c83c528de0804177cdbf0ac1080601c803104020eb4aa68e9a84031aa4100946f01b21af40188ead079600e41e283b5070e0214a2480f906a20202100d48f0d5103f60b48258815302140b482f504b100e607e948b01fa00e4a0b81e1292a20bc01880a9291e1f1c10040a981fa00e4a0b80a9278a0fbc02f81ef057e14bc0188011076902a607e8039278a092c127834d07de505c02f80dd03c2525415f852f006202a43e387c30766207c060853316422ad417985c709de2e52054c0fd00724f14125834d0d120fbca0b805f03c207a4a4a882f057e14bc01883b5102e0fec3c28af5038e2c84245858f05de191417980a9172205ac2d3464596022bfc58b8b2516e22c722d3c66322710fee57a879f16410fbe07e8039282e03741f786eb069a4bea1f7c0fd00724f14127941701ba1af41a683fb00e620dc0f482bf0a5e158c18a83ee87f703f401c93c50496093c1a6941700be07a4a4a86bd057e14bc01883ad1fbe2c8403c804107de40f43cf43ef872a0cdc30b82c78cee1e4c2fc4039857e14bc07e803929161a8433d86bd078a00c43df808505ea523c163906d26a209cc127824d10fe2f6c3628e9b002a01e407c8644858f00c41d780388403171c2454129802604a20ebcbdb0eb617e2036c1d7040100e601c80fd047236f4a45403981fa522c95980fd0d7a00c42d383ef00da04fc13d824f058e00e21f7c5a707de00c413d824d057e14bc12782c707f61bca2d3c03107964acc07e86bd078a169c036827b049e0b1c10e80399b7a178430b80388b4f19ec15f852f0f5a1a041f7c0fd291600c407e80d90b4e51bc35e867b0d56178430b83ef0d820ed474d81430e350fbe07e867b0d56185c03a873f07dd1c6eb2383368e1b0cb438647038b263ff214ecdcb05391a0634082f31722378c2928dec8d032ac4591852516310d3615f852f04e60d3416846718f2e17e229dc7712369131e0238fac892707cca1e447d865213da1f7c77d17fd0e16211920485e34514210914081fb00c407e82bf0a5e08e41788237065209cc43b82d51bfa007c0f081ef02e223a21c0c3bb07dd0bd63ae87590bf10abe15f852f078a0a141c2821f8e2202020dac1850ab1057e340808481fb43cc15f852f0ce209ec12780fd0512124a07ec0fd043e0afc297815f00ea03641e280310d8e06d415a8ab702d6499a10fc0fd0ce2087c13d824b049e057c55b80750062499c15782f518360e04196877c87032adc3b18031056a0e0408f83b51c9a1e7439a8c79269d0abe939926681fb03f410fc2bf0a5e0d34a4c40fd81e6057c6c5806b01b2097415f852f078a00c4049853b03ee1b1c07e81f30e06063c0e1847d17b2366c76d82af217e087c263470381261c0a1c0c2bf0a5e0e041438739066d1bf634294370e723242338c07502be034c6fe824b0dfa19c455b46fd81a637f4125823f02be01d407a86fc8e0701c406146fd80620e5c3389267101e417c37e42b59a4244e415a91cc8dfb36cc0138dea8de71e8403c8e9b00823242362c3af078a0f2c1638e9b043a00941858e0280730cdc01c831b004a3a6a346c7610109191e72882d0833b19ec2fc415fa1e6067415f852f01b209ec0af824f0c8d124e39c877c833b43cc069827b049a093c15f852f078a00c406c9499033a1a34249880e8d83526406c824d049e0afc297828500721b1c09983368d1b03cc6ea81f700720cda323c19d0ef919161e282c707963a6c040861d804a05822dcd2290536456a249c4930ee21db495192708a6721bc34644939cea0ab423bd1890ed246321e7c085072a07e43b043cb870a026c74d42b1870a0202059c95f1bd101f63df8084806300c403e8c72806311dc018807d078a124c30a93ff19b20f3c35e82b1016608ea158d4030092185400c946128d618bc1e58755045e0ac419a83670d061e44384879a892711dca4583ce88ef00c403e8990879f))) (q (ReplayFast.packedGroup 6 0x1014ad98225050e1ba43728ead289252bc15c9494872b019c31c8394895b097c7c14405a8de006c9924395a1ae0e5425643a1813a1042143c28705610d9605b80b9005d0bce37b8b5c850f0d945e682870eaa0f0c1b2819105e6193432985cf10a50d96179828700360d942da83a1090e1014033872e880b0e841438487003636e41b7427d803609f21d0c01b050e0bcc1b2827d0dcd0d96329875507860e82179c28705e60a1c1b284048e5f338c1b743658eaa0f0c1b24287850e006c6764287ab2a1c6c143848700361b041b7875317e10a1e12e872f044a2b84a4a86bd27aa406ca47935b06ce0a1a397d46f00364c2a396c01b04fa1ba238dc01b1fc51c2600d86c087372fec1d48d4486070e6c18147038262050401746f796da0ea459d46f39a1a0ea45f942b1803656547f1413b8fba0ac2096c13b025a00ba362c1830fe90dbe5af8b651a0d0d766668cf906ba335a1b4c36f19f20da45b5436f86d60dbc5ae46b98d6e1ae43f74169800e05a2058c5e70bde1d8405846c196be331c683468190a6519a156c03f27560ab401746718032072c0e680411055056e0f380a102b50c36415830c87330e641d28c14897312e46e5466f830a2ab20c4ce6925fa06220d8c4f709e606c42a485a486cb0d041b2456b8cda39f4737856b188119b6626890e8cc7090c3a245e98b4a47fc2cf45ab9be64ba421791868ab31af46c4436790320d9a152c1bd054914ce04381f309e50a9618f8532853f33a414f82a5056e48aa293c5dd0bd21d12253c51d1c4111ae388802f010e05c2224c683051d10162e785b8851b10dc7e5417b851a169c0bd42938cde13ca148c09b05260a440c186bd106d0fd61288312872b03bc0798e531bce3f943409472809f013c5d48b7d06c22e421b6c70906650d3e07c80f500322004aaa43138d3e1a8411e83ca85b31efc33b86aa859b1d4c0b042c9ab1e1dea11dc7250595013e0279632840b08fc003825b1f521faa027c35f06da36d2026cb9d1c4a149c7144031809a0b32014c0f30729006e014801b047500a60148031040a013c13b861108d600c401482050ffd0ad617a94ba840b006c11d82b5006200a40278659040a158c5d942b58052006c018804f040a1b6c0949530853b07bc7d34205803608ec0278029040a09dc9e242058052006c4728031009e193c308867b0bf20f1436d82690486081414e41278136049a143c29320da18bc8494031803608ec018801b21e500c601495ef009e0b249ea8277270203747af8ab70c9e07bc0f093c50062112432c86550b8e0a1c2b18170850f034c09480292bde0f1400d88e5006201e402082b502d62ea43b6866d04861f142fc8745050e10141da42c9809e00a413b95232bde0b6400d82c885b34f1400d87468593122c00d846f1a9d05d6281808481531a1c2fc404fa4d2006e014801b0152013c1648c7a809f0fd406c83c502ea00a4af78ea90626006c05482d9009e0b543179449069e0ae43f3434f8626006c01483f501b202a402782d50c5e51240ba95ef1d52129c01843138152006c09e8028815305d400d802900620fd41e280d9271e51bc35e834f0c221b8480d80fb062602a410883b4869f00a41fa946f0c5e52549c783c500360d3c9ea8559057251222acc34f00520fd4a37862f0d7a525400d80312892129eaa690ef045d0d3e01483f528de18bca4a80d9078a006c018834f042a36fc872806f0ac20abc1fdc09b05250d3e1fa873f02ea006c1a7802113c50b2680d8dc882eb0fd406c83c5003605d4014803107f6084405b81ad01720b2416a946f009d0b26317849905910fee1fa801b07f63282027c04f17f10fee35e803f1d210fd600d8c72872b03bc04386c6870f0e543c98670860f136c90942df812a118a00dc07500350816121826909e5006e00d82df00520c1c13b8204869b18f44ee431d861e0ed2183c01b20810b6e3f28778858f21bc13081f2848f18b487b401b80521964aca8975058e091c00d8031037a070c46a80ef01e601ac16d83b30d010b1e01486592b2a25d4014864f0036196406982db0dc201c406192951e760b1c3f481f10a210b1e038801b05b651cc51480290cb2034c13b8dfd2a8200c478d80ef01e6565432a864f01020b1c1da882311a10b1e0148031058e0ebc07f8395297a141c18f85a509e22ffa16dc0290036196406980f50dcd0ac63438866848f57bc014401b805219640698247003600a4035865901a609dc6fe95ef048e3aa445c8de71b4e0c1c55b4247ab2a00a4370895303ea196406982771bfa57bc32a82b116420c74396824685630b6c01482b100610c76590830793c6091a158c3870cf603fc4338974855b1c44183421f81de03cc01f87f3016e087a01cc2b102f500a6014803918e50a5e13d805b055900a61fd834d0cc6034c01480f50dd100a61a695950cc6034c03a803100521b943e187c70f7e0c745ff897509de129c14b80850eb6293c3c3431d8cc6034c1a680290dca00c43e387c32b2a01d41948dc280530d3418e866300510c76018834d0de60ed41e095950cc6034c038806b00ea00e4374846501f203c42428a5b1006020418e86c10d5a1b1430b83f511720e1ca5e80850b4a141c2778bfe87eb00e4050855907ea39646b98c351cbe16ac71a431d9d5a296c30c8dbd058e0c72379c34d0422) (q (ReplayFast.packedGroup 6 0x251e0f185c684df1edc1374945967213da493cf952c250b3e16182ce88eb251499c847508e22c7a186c141061922c629987328fa709a449347b3905e366c82d466d98aa1f4c2388d748acf19b42b387b2834f20bc0338523034e0b3a0e2c1e903c2071212ac2c326ed094e6cf825304aa017c23140df81be22c24a2d33d1c4d118623080df082924ee3b48390926b0444185493393361232498cda31f1924b6484850e836f4af4211917c835706dc0d580808e0f1ef43838f448c5718ac1924927927e151c0ba891c924b525c248491d84d251022b5c4d309b2130c99545678ad6159c2c08c5092371f743f281d6922344fc21191f2921f108c90349098fba1f943f481d6920f19e4556466f8cf2113c33748fb877617e214dc4150b420a6a47ac017004a3f3c062455b8f22156a1ccc399197e3072477c77123791e661db87990e1523ae11e87ca91ab006c4ed436199760d8465b474b99a634c41b08cf087e7025c1f94039a6fa00e21b6c74b28550ace159836d16790ace1d282b290b32d8468785251a2d1bce1f583ed0bce2dea223c4470de51d2e3a588588213006c4ff40e382120fc400e80e3082a4dc21bbc02d11ca0dda411c01b15b51f2641187c885cf2c546ef82e71ad123464d38db90a3d0e9e00d8cfc871f4dc41c780e307e10db61d38b4686ab4f7c5af42f586da22ca16fc08f05bd056e1aa835305ea07bc33c815a81330264040473d8e7a10d421b92f48e7b462c219918686e70dcc19d472b8e561cf42fc47d18b2e1f42466c2690969230e12187a491670ccc7dd833a915f1af43c3482792c6209a030c061021122963e086a8912f0124636435d86ba31720f2d44303ca50da249c5070925221e0df80c080cb01942314885826e030243fc22707121ce243cc02d08dd21de016848a90e3006c4564867843617e21acc2f506b11a5e356869690a300b406047238c5e31d238ec08507761d821c4c67f0d06042a0c6c38903191bde44486338ed218ca2dfc08717d50e4639185d10e390e3e3fe845a86870e3c1c882850b7d0af61a18b4a85370a6c42886f6853f0af414f486382221e0242ec4db098647da428c43519511e6e0f3879a909f0f1441fc02d18d520de00c81bd11dd045600d8114906300b4635827d1bf90b961e181112a5d045629789b505ca277a088c111022918fe01686a887df1e8c9c082e2830306041f741939cf2064c20f918287df164c1f7438598c6342c31f8d0885e30bc421b8384905b057c207467d85a632320afc67d02bd209e5db8ba0903f09f4a4c8c6a903b180c6cc40fd845e03f2158c2b11c4920560868bd290270f0c3aa83408a3f340c5af851f1a15204639f909a901f1fbc1a346f38de633b23dfc44b1fd23cea1e5c3c307950beeafe8e7485c30b843df82fb17c920365e68324900b58c418d47ff905e50dc82d47598eaa1d623f7c5e70bbe197a18ec33b063a0cda3f5ce3f19360bec6f1451196d234d428c8d2e85c30b8461041598a22142c0ac88548fcf22e475447d394623892386ca2f0e191f3e3fe84608f631ec416a47c580a61cda170cbe505c2302a3dfcbe505ca3002169d5b300b656c406c82d28f5f17bc5df44bd89ee13cc2c584bc80fb2f3403e44b9897e12e23cfc01b18c91e6e0ef81c48d1f035434747978eb621fa3c5c75b10f11a7600c869c8f1300b490644ab8b2212aa3c3d5a510ed1dde00d8d788a2f145c418476789ca2d023aec01b2bbd148e3ad8766895b148c256451581ba14522b0c3c50ac1170600d85c08eb74e3c47244b78d421a7c01688e50bf105a611f816885fb0f1417e4117822e12da3acd4110fa51d1607588148e7f00b403f439b873633e21b4c36916910c1e2698306815300b447280a8860f1364183429d8ac60a72399c4f309ee164c25e455f802a157a37bc29b263a108c8d6429b88560a6a35cd00f247d1adea0888128ce7214c39295c28cdf19bc0404115822a02022e7cd9729da4eda291c265000d12b62568006894f00643eb430585820c1224cc6ad0a1d02a63c180a8890f06c485784f6847719cc37286b704750a4e14984f6890b25dc2918a3a857327d4788429b885e0a6a158c4a717390a1e6858ced06c2333a016c02d00ea0a1a016c02d056107763508787047a2f6a016d595005a006c242801b0572077415844858cb2318a202c0f901e202020eec1dd0cb20a1a0eec287003600b42028487090a3d242dc8ead1e760772202c6e90d723d244da43f5847e001c11283f483af075c04242b98d820dbc3998ec68523371469b4287805a006c63141dd8d820dbc75b875303ba07c41a042579b7e085424c856104ad09662108982805b0a1c10a825d00d201bc12c802d080a0894ad98559130a18bc816949501b20c4c2b486e705220ae48724373866e0ebc18d402d84b20a1c12e801b005a0894ad985591ad61ba437284850d421a7c1b980670ea216d628d86cd0fba075a016c25d04b238144c8802c872b20643a887b701090966143806f00d2085412e84050b6a09644c290e5205a525406c82910ad109662da801b04ba10142ac8d6b050e0854034806f2b660e5412c8ce30a35096612e84050ab235ac143821500d201bcad983950b6a006c12c86370d9916d612e84050ab256cc143806f00d216d43268985205a36fca4a8561045e1a0c14845b584ba) (ReplayFast.packedGroup 6 0x2044034807a8a7b18b462745398dbe1172293c1f310a914562c584a5114e171c3ee891487f719641fd44a7805a172c0f0941711a900d601a933e891f35bc82d43bd8b1a3e3200bc017003e01ea0eec6dd03b9039e02b80e687730ef41dc8d9c88e313dc38384f2883b372c42b43f18182445c24843ab91761272157c211039604c40a082ae84af095c67e435b803633d491e8d3a85fb0ba437542efa362108c9904283874a30aa12bcd0908e2341a10fc025062a3a6a013cd0b199e33b40138b5e842b00b43364147991a04f60169278825f006c0348fe2825713dc21f86ad116101be016806e822b55fc67d40d5805a09f46fe869280eb006c034802d050501be00d827d19e234bc6fe82e9198101a608a80ad026e02b403480b7017201bc01686e300ea051a034c06f042a00b403a812b028e01a407d80ad042a07bc06a87b502e104ae03780f1025d020e09e87ef028e1844314880f10320c92037c0ad00ea01bc332821e80df01d403780ad010605b409582af0cca168a041c2150bfe02b409b80f100ea01bc03480ad042a00b434e83b305de1fcc9b582fd00ea020c41882570c6e1dec29342fd842a03c4056802d00ea01a4037869d07660bbc3f98569010614e403a946d10610bbe113822306b60d5a157c1c1094e06aa144c7df0f9502b603a884f042a02b4034897701b201bc15f852f08d60abc4bb8215015a01a406c806f057e14bc23580752926036433e80fb05120a1441d42af883a0872056c0ad022b0f144bb40ad842a00b4034806f00ea03c408a80ac825f01d410a806900de00b408ac14708d620c417e862f0136095a056c075004203c403a8215015a05549b58ce307e102b60788075042a123c056812f0ad2026c17e40ad81e20abc10e807500de01a410a802d022a11ac04d80ac855f020c03a848f042a05c40a7853903ce01bc41f82af0eb60eac28a8700855f020c03a80f1091e08540b8853903ce01bc034802d107e19f4157875b07560a2449183b50c36440c3dd82ee8a7300b419b84b90fd5123e03a848f0efa020c1fd44af803634021fdc01b1fcd0fc6016811507f50e161dd83f08537168414d82bc869712bc1a54357844a0d5a1adc8651d510d5e1118e0513690bf6016881e85cb00b42444293852615dc2ba8bfc85a71edc38e42ad87820ed4b0642939a7e160c5fb42538c321a9a0c0c321070d04e6308848927d248342314083810604e403a806f005a060405b81150dc506060418139042a17fc10a80830272329c0c0853f0b3200b42448977018b35bc3d94083842a00b404180c50786054c101806900de01d40778293027a094c111802f055a044447a835712ce25e2149c15307860d6c2354253810603bc0628153042a0f0c101812f80de01a41e1821508d6089403a833d042a058c1728e050a7a1fd2062c13f0189035e21992aa818b020c03a8215005a05c40a7811500ea1fd404980ad85a620c2041c21504a6006404181ef01aa035c0974083842a433c10a80ad010601d40378c6d04a60854016813f0a72324c0b881f105f9020e10a8083015b054cada408380ea01bc0348253042a00b4041848f018a04fc19a84f30bc205c440a86b302aa0a4c4318c6a810701d403782530032085401680e9003604fc29c8171027a0e141ae87111b16490c8c491eb25a6020c05642fd8c2e1d042a8425384a603c42b042538d1a094c6ff807500de00b41da8c6b055f08542b482af05f925e61a983570c6e52ba129c68d04a60f0c0a984050ac1094e1298561842a382a129c07500de1a3410a802d091225dc3ad856105fa548c388809f04a525de016807518d51a360f382152b690fee34683fb10610e862a683a08bff254c0b8412f825e05c221cc5ff08710b861708a430af631820c6c09b03190c6e354856d1b760c6a1fdc0752b62512416985610bce0fea362c01b0a351a360c386c48aa3504c742868c88231544208497395d22b7a4b8c01b19911f8606081bb0fc125be13e8c3921a925b630083d092d709f486a83c50109215e00d885691f70d0447d4363a82e0d8c16849698c2e198a4b3c7e526ed01b60368b1092cb05a412d46538a4e3b242ad4251847e001c36e8251061516f614e941684a309442de43678ca60d9a189c3c30625253e1338ed286f30de44a747b18eb61ec202ac01900a9055e3ad815692c7085c5a747078cee1c1a0cec22703391bf6472802d15311bae472802d13bd16d62da8fe28d0318a434042ad87820ab21e7c3c1079d0b1e01582c68d9b089c37e42978cb20a5a191c0710645141628295c682771f9409d42f78d9a3f8a0c4c1890dd50aae15582f68b7b08a42de43e38c260f8a2abc6170aad1a363d78e410d190d0e18b83428297143c0a545a785aa191c0f4943e882b084c34e439987322fd204cc0990b4e1052222c58d0889241e7ca88b88133241c04c841492c3092c6dc431b9a460c6a3e9c31b0a2a096a361d2f70ed24bca22ec4e90fa50d169b8845d0d860fc205ecc1726ee0d1405e4253a6b2416c129495f838a118a4acc23d15cd199633289ba92af005c89240ed814e03b23e2c0350f89067e8d69265033e4a9a4aac1850ab5114602e84508e0b18d438249518a5e292c1748a1a929f23946e7875692533ddc0d3c82f034d0b3e29194b7059d069e0d380670bba24a24a4c8290245))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc25f877d0bc24f7425e85c3063a329c4d382fa83ab1df40ea41b58c22185c3be81b503ab006c68541b58c2e186430886a1066e1df400d81d51b9612e40da83b70f321c9c57781f509822b6a0fac5a9060d06d63be81b483ab184430b801b0c321b7419b802d15b207d40ea81f780362b6442b8cf125660be463341d58c22185c00d8d290e923cbc30c833b072e0c243be85e10bba1d8466980850efe0e0c670874b19e207541048aea83eb184430b801b0c321df40fa877d0e960bea0fac01b036b338c9de8481115906163e089688307184c3db869f0db605ee121886682c300ac02182791cb9057e2409384828f09f4ad190d4827b186409e8acf0c8d04f60218619059e19ec09e86bd0d4d04f630c82cf0cf631b43c38183043e3cf42db41038c321d6ca488047028e04f46ea867b01261e3c1d7815f020602fa0afc24d049e0d0c2fc4147808e18640a38c170d5200b405f41478d7a504a09ec0470c3249f47b58acf04a904e611782cc824b4f74088c877091103461e2808503f608f4127906c816719e45de40a180d22042018c10b118500ae0a3802b006201a41584031806201a440882771b72006c1aa409f9a920d7c5ba402b805601a4408817b0cae19440a3802d0912027c22680a106f619e40598672814301a44088277005a051c01584892a4603d404f82790fce01ac29e80310e5e0d5204fc09f00d2204413b802d028e00ac244952301ea09e40508ea924f10286050802d028e00ac078817b1b9204e474c83408167195c01680b2814301a4408817b0cae00b405080b38be61a9a050c63f005a051c01584890fda034472280f1013e03d40f580a100d220440f8817b064612a4059834b0b42159c15c40b382f600ac07a8069102201ac75c886f1bb9027e0348811005a00ac07a817b0cae1944113809f2c2a02cc0ce867b0f5e1fb433940b3a13e176c781409f84fa01a4408807100d609dc0bd86510cae00ac0168147091202cc11380f901ea027c43f8e451d3204940888b77027a200428289550bd20d3c2cf413da47616940c294bc816714f47e9809e806300ac0598069102209dca91827902f6195c018813c813f089c068887f013e1a14a2189271b3600bc40c8793063212ca088c7af033902ce015814705c900c607a802d164236ec55b402b80d220440bd814704ee09e412e802d005632cc018811102be0584059866d25de4b6493d923f230a183400d82e90c4e1f12059c069028e05ec0158cb30062254c75b80b282c301a40168161174e05ec0158cb30062254c016851d1d6e39220b0c147005a395a0afc069102209e413b814702f600ac0188953040e057c0b086b500d20d520b0c069005a2d6c348835f180a01a40168b5b06be36c20afc15f00d220440bd803103ea195c328802d044e06743a786c90f5d057e034881104f2051c0bd802b196600c44a98eb7036904460fa86510ee6044439c815f071205820dac02d0cda353c12b416186821542088c65705f900c60bd8031028e1cec037c0690e1100c601880f301de028c0158cb300d220440bd86570ca2051c13b827902c2098419b82290222024404a8093036a372c279806e836b0cdc01693c905b648ec343822f0635058614d8069102201c491d80ef01e6570c2df84e9010e01ac0fb82a502c200641998757036a3e8a0b0c069102203cc077808700d600b418f92e102c2080c4a88028854b48ec6dc87531d6e511c0f382bd054a0cca15ec31f1ed20eda14dc6310036095e034836e845303cc07780a304c2197419b403180d220440bd8279006202dc07980ef014601ac03880690eb2095c4ad81ad04c20cdc04082290d2d095e00c833b06660434363403182f61dcca23817b0056051c016866d016e028c03488110ca209e4354873b05361b1c39c813104c20e244ee86c0805701a4408817b0cae01ac13c807101b600c405180f304ae1dcc15e802500560b1c24c8e450e521f3a15ec17b006201a440882bd0d8e1afc94a42bd82f6095c0a3873b053701a42428a4684af05ec16d8ed1033f3a643bc403180d220440bd81f5057a0c5c16d8069102205ec15e802b004a051c13c8ed11c8a3a6425480310962404a018c1f50cae194409283bf01b603ec108825d005a03a443594430cf2102475485a9053600c412b819e862f00ac3b98317077e090c0af886a862f00ac35f42bd80d2204413c814702f6194432b82772a460bf4363840d10d61444297873900d22044363840d103201ac038825d01b603ec10889531ba601a415e83b5062e1e4c1c38337013e1c346968344857b036c07d82111ba600b4074801b1296095c21d868f0816169401882bd033d14be03488110d8e10340fa88530e4a0b6a288c40d005a372217eca1b0be600b4353852f044e3aa417e434da5560c02145c34d1a9d05ee034871b028f01a44088277005a508407a81470f56372400d80d502f6234439e417b805a1eac6e4848300d205ec930853f081d05ee03488d0828f006c0a3942100d2204432b8483196619442b0822701e2086413b806b00e215a42f786830cfe1ec411785772b8605ec145802f0a6614422bbc77317e21446034802d199614422b4c2270cae20645e3886a8ac3089c31887531d6e1de40f886ff071217e20a3c069102209dc00d81468aa33734646802d0d2514fe2c58ada80f7) (q (ReplayFast.packedGroup 6 0x22ec77992bb2bf2112c947803d0cd6352c140917d0012003c9fe87370a6a1bcc2ea84f909464b0c2a292c509a6035a0dac1b7259210840da41fb80ea48dc0db92c90c1203a493b825f003607ec8be84371bf22124422881b121a080495e86b10c81080603a9237036e4b24074927704be07ec8be8df91082201c160928f2bf24dec95d843d11e107fe304801b04b217020fdc0e924ee0b044bf928e836f07ec03a923701d249dc2e08841109a4db40db825f003603d401f8fad251e0b047798937257614dc95e41fb80ea48dc07492770b82210442681b704be03d401f8fad04f64a3c01082c11de64aea0dbc1b501d249dc03a92370b8206dc42188092c524b1c74a92b4836b03a493b8075246e03ae12f811a81d303a45cc81fa81d307ec0748075246e06d4963826d0c06006c0ff92c9007a08b4424888b04024b04075917d11fa0f542158419258a4af41e686792bc61d0a100c1b5258e01d491b860304da006c1168843101258fc95d8849111607ec0748f432746355449492bd0e8e109c8be41ff83f603a403a9237036a4b1c1368603003600f41168849108a210c445890d10121a6cb1f92bd257623f41ea894d115610cc8be92c1258a112c1e693fd0a8a372a0fdc075246e006c0da92c704da08b44218809256a1df43b88b230c9250c4ae488fd00d21b5c30f92bb097e2ea49608f3b09061b620dac1b504ee20441ee815b22fa006c1128075246e253460492c9036e184433c82b4836b01d491b826b2569056e13b805b024f00fc03d40cf8c06358c62d407580ea57bc9634075819e4b2403a812702b64ad203ad5ef024e033c964807522fa10dc95a8223102216e4ac794bb18fd049e09380cf04f21dda093d5ef0036033c96492b5258e1b4c0da80cf25924b1c369812704e609f447181fb21aa07f614e82d483f7006c95a816b16d1049e06792c90da617f413e801b04ba01d48be843701d2049c471803304e649dc6fe8305251e22e42e792bc824f006c0da92b480eb01d41398126836b449c95c4127824e00b40da407583f6238c09392b504fa37f40b5807483f7049c01680cf25924ad495c801b078e33dc369802b258d049e0fd8273024e4354263827d05a107ee09381b5a56a033c964804728064b1c0adc2710369049e0938335008e033c964876f017e131c9628095011e4af4212941705cd049e02380cf25920ca495c80bf0182221c263809523524b1495f92bd084a16ea067c0cf22fa524413992770206550494782c1003632f2067c01b019e049c4c88273027a4352093c991024e4a3c30c8789293209cc8349276819f049c05186190446033c021899104e6056a067c1fb005a049c0fe80cf05c507f613e946d05a107ee0168127251e4ad41ae827324ee0b0409e836112e1049e95a867b0036049c2db81fd03f6026c01292b50036049c11b8f3d29a209cc45741fd8cf64ad400d8c1f024d07eea9f92b50036049c0fbc2730279049e33d8619044631b444b8015066a54fc74d90ef024e3cf4352820106ba0ad41b441f58a8a366a0eac02d0397006c7c541b58036360a0d8c83105c506360eb8384830f006c0168f7e82f7179c33d836282970a24372410d8f7205ea076ccad07b1019613d8810807307bc0324017802e01f401c86190c2e18442f285e10bba09ec02d80ed27821234199833b021a010401780df12de1f4a076c6110c32005c13d805b029601f4076804100f205bc2e340ed802e01f401c86190c2e18442f0833721aa4acc0768373091a087c417414b80fa00e4248413f91660ccc18a838b0f01005e01c80170d5104e60208170802f01f400b855f00fe185c09c80390c3217942f08491091a085ca6385c727823804199960d03da0634417894081e3124c040407d80721aa430c8611014209ec11f80070c2e1df401c813f278201ac03880f101f217942f085df0bba0ebc03e89330296096c3b0927d0ffe049c2848404829708fc00383510cde061a09fc0a100e203e403481390072186430b86110efa363c00d86a912863f8a09cc0390d5204fc2f281b1029604e409f82110766072a0a5c0f5027d04e609f80f50c22185c09f806900721aa4a4b859d0b2a17840da8eb9127e052c3de93c1042204c45e6880d055e068c09c8bfe82971fa40f895b7029506d609f85e5036301a44008810830f1f945ab8462827f03b401c892481db1aa401cc6190c2200b40d88041007204dc0da40398362047430886190c2e1df435086dd005a17942f085df0d120ab409f81d500362fcc076818715ae2b9456985810fe21c5c1d4852503fe0ff414c820d15521b441b5831f076a2b740b6816f06a62b0430e824b0071061e3be811d003603b45f9802d0182061c2d482930d8615ac29d9441014e0b9c3cf89610881061e3be811d003603b40168d0d00362fcc0fe80c1008204743be87f10e2e160c13f81f5014e0b9c42c8cdf02520a7410b821d030e11aa0fac8ef08ed03b65f9802d08ca0e6c5718d171a8a160405380ed0a86033469e84811a49075600d80c10efa2fcc6988ad91a1e029c0fb874b08ed04fe0168041027e06d689588108363185c0da84f30c2218643be86a10dba17842ee833b066e205435981d503ea06c41878471010a1d7c39983b483630cec0d8833709ee13cc1db8727075a0e0c7678487079d07d600d8337102a) (ReplayFast.packedGroup 6 0x97413c8277239e474c8f785c1108221340de89570f42022490080530c4e3bcc1248f9d057e0cf419f91d900121c9c4024089837a07ac13c91cf04ee474c2e08841111e078c01588e51ee201742288537196618b457a9207087a451c0448c7d0846100c90b86670c2221ca0dec1e3005606f49008e45098212420dec1eb04f2473c13b91d30b82210440381e3037907c627d8e3883d7078c01587a283c700ac370921703c6056c0909147239e47bc21b8e4283c71b8490b81e324021b7c36591d303d607c490381ff040d07c636f86e1242e078c90091d303d6181c0f88207abda473a0f8c02b0abe189c029801b11ca097c01e822d0e6e210415f82c1100e4764342829506ce328c84e900e83d7189c029801b0d963dc412e82790c9e19548e791ef045a07fc4209207109a09247ce833f23b200240fc944283c71b8490b86cb02c2008429b91cf04ee481c0ff91d2837b00ac246843d11e2474c1ee919f08a906c601f8f2882d3112c78b41679b7647620a1c6790a8a33ac5c280250671034658d8d5108c61f7490740598c220dfc32d862b1d09015657a8b8b00ae016421f4007805a018400387c70b2e0154677848b030e2352003c007005a2394350869f02861b743ee80d111a9001e3a0800708fa1f32003c1430dba1a7c030802d11ca09ec11f8169000e12dc395826909dd050e03088e719dd03a601680c10b3a03a43a084f681d300b427a40d5a6e618749dc40c3818206a40228137036620f404fc09f110e06c204fc06902ce028c0a183010652088c04f80e903d6011406a8619018643ac41989590d5103560b380a302860c0419481eb0fc61f2c2238167008a51cc051814306020ca4003823f212e420421080d48363251c04f416783c6027c0df85c68287050c11584ad013e07ac0f185c71b02595c7254143813e078c03488870b8d027e04f80e903d607c43f483c50286143cae1821e828703a41e282071b01027e051809f0602059c07481eb000e0f0c1e28045028606f40d88225097e137c264800920ea443419f8acd00d22aca112c1430146027c18081b1037a03a41e282e1037a028c0b380e903d6001c11f83c504f600ac5c5842915d906c65f780070b8221049b6801b201a0b0449b84792195050e0f5814301d2423405181672072447c3f187cd17de1aa480691190f4e08920a1c0e9078a0d6c11783c501d206c4051809f060207ac3f187cd003608a42bd857317be050c6068c2505d23162117c1b10146027c00d84d3069908a62ba85792555027e07483c5013e4352112c00707820f14114409f844a2fbc051816703d6001c3f183c1078a0ca43e6809f20ea412c7f990230f5208a616083751aad027e5f78007078608a419f809f058240747fb87a90bad08a681286ef1fdd027e03483c3078a354c6a38d4d0af2027a112cbef201a0ca483286ef211906c612e81b0843f25d4103c06921a907ae19781eb0363001c11f83c5036107ae20d81eb0cb200ac3f187e912d507ae1968207083607ac106c069110907ae00c81f10fda07ac3f489f30bc6143c12387a51cce36042ab950c840f07c40f187e909d613b428785c70e7625f2100c0950f7d07b6a4b82908307185c0c1826e83cb01a447281ec83bb011c19d41a7925a07c40eb419b80d20b8a07ece8d1faa03f20c5c1e103de04e20c3c3c50d3e1a8401688e50dba034448d8d6f105e548c062848f0ffe093c0c583af03c9048e07f80e7002e1b3c756819d0aba1a24091801b1a0234346858adb1fce1c5c0aa818718c600b44728ced11aa505c291805f04960a1c1fe801117e5048e00d80e701fe3ab400b86cf033a00b4472812311aa340418887531a0614642de8b5e81ff039c3e3802d11ca018435087c10d3e1d44a4b80c10b2e16343de84810dba0db407f8169095e24e438585a711a903fe016836d1f1a1b7447284b701fe304c1e081dd04d23f9c3ed8939050503fe77c919104d224e400d88d281cf1cb4030c6110dc201842e581e101ce00b432780ff0bde083207fc6110dc201842e286db01ce09e4016864f01d223942fc86ab082e0802030c0e704f2066c073864f0cb203a437086db0c2200b44728207024603fc0d3876100c217bc00d85b4834f00b407382070336196437081a7223a11bc12e801b1a16341c14385210d7108363cb88d4834f03a401688e50c22039c327812301fe246c33d81a711a9081e30880e701d21b6c01688e50c9e19e42fc86e102461aac0eb81fb09560fea100c1f90f8e0cca0fdc0e308c23e320cdc02d11ca1b6c073864f062603a4370861102461aac07f867b094e1d7c32c86c482f7246c28541238cee1882073c6e10c22039c35580e901d61ef42e2802d11ca1a0431688210fba006c17b40e781d21b8436d8611005a23942f385ef0cf219ec1a090e50eaa1d4c391817b071e157c07383ee81d7184401688e501fe086c43a866081d30f1406bc02d11a901d62728442801f135c0cd8122801303a493b800f258e189403a923704c60024960803d00362074321400f801e00ac074927700ea48dc06b80ea836f212c2e041b58056397206bc009258210ac20c842f258a4af41e6917c801f477c26d8075246e03a493b801b04be403a004c0e924ee01d491b800910821702004c1b5257a07ec03a9237036e4b2430480e924ee097c00d936d109a))) (q (ReplayFast.packedGroup 6 0xf8a028c24900a10036124800c852309241dd428f84920c92141c24906150a0612482a884d3092413442438492090a13fc24926d50876124821c8437092410d41f9849207e20f9c24903e5068e12481a284e3092438a410b8492042a043c249010d0216124808481030924040426f80822f52136c1370a810456181811484d749841d3426790f219b2130c24909c6382212dc67b002e1aaa12cc249041e1c8210bc2170f29094ea47806127a908be2be88d8832320643bd410d8492193c030802d11ca064408641e382461aa20e5c44b0de5060602680c0817b130c725402183020ed2008c2490c26018470d87c128263a1433b810b1f8d000600891fb017a47f401091f50002471413688aa8003000412981208043094c0008121238a00448fd8001017a47f400d86d304da216c11691f1108a18e40f5890d046647ca008c00104ee072c008802123e1072e000827700b6094c05e91fd122e048489f91c5086e02ee15d8d9080230f6c0008985057e02f48fe91f52a8610b4008913f039617c40f14011800209dc40883dd130a016c1298019007e08bc2ac8c1702a6004405d422fa3ea02f48fe800104ee10b412983488003474405e91fd04b247ec3698625045e47c400091c50b8207fc420884323e64db44268809129e190c8ea95f923e9000605e91fd04b247ec36991d104ce181c00091d5086223fc9b6884d129d00068e8825923f6000412980bd23fa10dc263913e8003189405e91fd0da6099c303843105da3abc47f8903227e0004426890d165a1d7415f86670c7908be05e91fd0da6099c00d805304d608bc16088ff12064754403890d120208cc21e937b23e509668e891e104ca57bc8e285c11082213409491d1057e548c7798cb323e1094e00d802d017a47f40158c5f23f502f605e83a6844b09f487994990251072e00d8744817b02f40e591f9086a107c215913f23e647d407a8ee106f20df424841cb817a15b4875822523f6072c8fa820704b224448e2867904a5072e0e591fa844b02f4af793e9238a098448840bd80c2092405e827d0d3e0064350802d044a47e43de81d70cea006c374825b122209bc75f83bc84df006440c851a84b7092401f87e1018206c401c94970221089621a841f227e06c48f940bd84b647e421a841f085644fc8f991f5007e08946bd80f5017a04a212dc25b238a09bc081812884df096c8e286190e262442135d21d045d096e12d8261227e2444217867917c647d2130c2490056006c01f815b044a47448ea825f0b820b04420936d109a24dc77991f323e23c5c22b81bc84b7582c12d425984da006c00c8911116a0964004425ba3f6096c00d826d045a210c40488fd0c923e9442e87630c2e3b2212dd1fb097e23f212cc2491812403c48884bf099a050c8fb42578ff20b2a01ac603054200d2124c3c5025108a64418074825706ec04a85452bc6046c65c85ef0255078e8f9937b23a904361148655021a078a11ac01b1efe318a101c273102201a409041758c12231445d884b123208d434a8d7e815b01a46e787312c72151c05681e10b86124408886bb02ea118a056c155040602b204fc949119d00a604f8028848f01843d642338c0e1a6a117c6012c7d08ae7a48356845301841bb40af813e02ba01cc7e50071027604e8410844b01347d6421f805601fa026c02d0099082e09b830c81c718b407140ad815a54f20f1c01911d5059e15982f282532354016927e81471ba403086e680cb028c105404d809a059ca10404d825200ac3be8dbb02ce089c026806510060282026c619005601a433d828f1baa50dc74d954d2566013c02640659b7618642b690eb0d5200ac094806910220194038806b25360ebc09f825a809b29640264167802e36ea094c6171b7503ae2b693e90ff20efa041c25d102101f66e683a6801301f490b860701d6002490a8129228e10dc1ea888d0106212c26291ce8253002490a801b00fa485c7b88083239e09b447e88ab18120c1c9048421240e12fc6e5811babc615142f78cb909762f740f940eb807a020c8e7407d83c6020c8e7811b01d648241039147025201f40b3420781ea0fc20f5c44b1e7504a608d81290d4e302433c890e82cf1aa4248949706d904a608d82a102cd046e09481e30106046c8e741e380124854041826d239d04a601681eb040e480412e805d214e39740f1802d11ca10bc21b921702524822103c083239e00f400492150d9608cc42188090c921dc48f741eb8106473c004885f242906f604a88e5007e0de402a8711087d04a67b884350846484c9038b7f0cf2112c655818c81d700240e592148107010c13e80831022066c044c12900f5020e041827304fa006c00480891a121b94139813d11a9022600d8ad50012485436982eb242e04f465e408384e609f400d802d1bfa49e2004c0092bde473a004c00924123dc404481bd085a10bc2158419242e451c90992070cf23b842a580eb010506f600d81bd011200240109543130a519460441e3807e451a0dec009241206f49038419003636420dec009241206f413591ee837b006c60488ab085e485c78b914681130024904825d04ee474c2e08841100e21340448cb32402014c31390011f3a481c9bd91d88113022490b806104ee548c01590d4811309dc8e985c11092222c01e8009282a4822004c02b03d6) (q (ReplayFast.packedGroup 6 0x636774879d2b25010e26e81970086434a0bec18d1111010e37083f92c4e1e743d5817d0ec6433482b93c10086420a0cbc60b02a106360cc88b68303104c1d1860b09ca05420b8c035001205c42098679030213fc0cb879d02fa13f43de87c7003217640c684cd033e0e7c2b6854504d21aec207418d806e19e407b82dd0336211c2cd84670c32363402e818c832f19e40cb84fd0d561b3c30c8467033e066c42384c4833f139426680770daa0e7a0cdc5b10b5a18ca0cbc5af0b5a15c421a84df02fa223444487a9109623842ec8589033201dc19484c508cd060633c80611b9105f62d785ad0ae210d426f8cae82e319e400b816d84fa006c2d985b10b5a1a9c35586cb0dd605943c681d71a3a05a62408d3282cb16cc2d785ad1a3e120469b41518846406444d8eb2829f345437888bb1585051e2d885ad0c1600dc1ec88831112223c465901920ae1db429441438b5e16c42d68e4f1c7a391c4849556826b104c21a84fc81ef3444073d3c3250d027e37b8d1080931bb436a40438b6216b40cb816b013e14b201ac0430b5a012435480351dc2006c07a88f91a0d00d602480e701ee002401a80430d5216b409a8943022220bc1ad41358b66136409a84831c5504d62d68e3c81cf0e8c02480690012039c26f84cd09ca13f41cf8d8100ed039e01a8469080e228447089130012010c354879d01ce13f41c8876300b213fc3b5846c81cf16bc2d6841f0b0d012602180350d52012478b882f21a9012600d80c10b5e16b40f6404381ce00b401a85ad0036010c088882f18e1010e00d80e709023c5c370802d001216cc2d785b10182347c68e8dc527ba3b1c6938d1b0e2e349201ac01b009a16b401a80431a762b7c17f8cf48087445c0c0403584fa006c2d985ad19fe341c24080a2801304d41c68009226a0124029912f006a43740218fb7007a25fc80f840708fe228a09acf25006a4374098c423074d014e31686e1033e3f1a01ac0431f6e01240049135071a355429b95f902d23fac897901f1e4a098c01a8849111604c44304043809201741c68451001244d42d9804300a6058403d90dd225e41dc1398679039657e42258feb1d82407c76382c10ee235f2024d0bb00923edc83b805321ba080c2d985b11fd609940be8907203d014e0049135071a006c1d380430b6216b4211841f1e4a448407a8055058e03040818155002a25cc6794049a176002489a838d0b6616c4024912f0c221b843258feb00a6189c1f381b71131012685d838d250e224c403889f1106218409890dd0092101c792897f203d04c625f8009226a0e3426984c3221e050c89040498c1e17aa004c009071a04c486e844b00923edc34485b308a2058489786d30dca38ca098c01b001201247db81310da60584897413188424a4c9b28232801342ec0248fb70262201c44180091c263c92098c0430b6616c41f093d9250e012c7f5912f04ea01ea004c0491f6e0e342d985b101ea030c00481311106201c1f093d9250e012c7f5912f04ea245a098c03b0c0e0e341ea83d7084210cc25f84cf21ba448408d910e824f181c60740df88424a4a024c0491e4a026621b83a6809300fc1c680f50092239404c90dd012a0de41d38433224211ec0958009221e24ac26788411176493a04cc03f071a03d402485b30b5e16c4334842107fe228c44e884b112208b412e8e5d024e42ec025805b07ce189c7f5404985463eb480f40398b6616c412f817c80271b8400987dd0f6e1e3c4c8818708921dd409a401393221a7c350802d11ca1aec04288190796075c0c3801304860b34814921905be08dc05f401391ca0f2c0eb80850f9a51c40a3801303be1e6c01c81370131004e042814711ca075c1588013089e06ac20e4013810a20641e581d701be004c024818d12bd037e0a793450262037a0a7c1c5066a1c142314147a7de011c01c82c6826b50e435086e1005a1ef43db8991026a247c7b580c3066a05e412888e8826b073409b8bfe818b134c21b932e802b083c2fa814f02da054400a807b041e04d403482e5018a163c2cc8281292e3504246812310ae09f43bb8147055e372a0a7c16d02a20054107813502e2053c03488e5005e03140b28093282e3baa0b2c0c502da163c357820f02a204d40b8806911ca00540a9949710163504246825b0d7a4e041ee86e4802b05b4062820f02a204d40b8815303ce01a400a8073007e09140cd8d41091a4e04a0b90ef02c9066e039819a818b05b403488db0b1e0b9406290d482a301a44728013003a05440d586e282db083c2e3413580d2239409a816d04b10b9609b84c082730554107813904b10a96350869f0549092606980a283071f0c00c8182815b0924056411b8492046a095c2490255050e124814283cb09240f241bd849206f20c1c24903050156124805480b3092402c40f1849203c2170c24907e50636124818c830b09240c2417b849205ea07ec24901f900c6124803085a7092429c42cf8492149a166c24905a50b2e12488fa858f09243f042bf849225a215ec24907a5026612480988577092448e420b8492082a15cc2490c890ad6124845c835709240d542b3849224d2158c24911990abe12488c2855b092443f42a9849220b20ebc24903ad0a96124839485430924331429b849216d214cc2490701073e12481ce852b092433a42938492) (ReplayFast.packedGroup 6 0x140c36a85471e0a037c78f86170595025603d8f1902c616c42d685310ee23bd203dc04b1dfe058c00e8ed7082600242d885ad0c2618b403d88cf0a5614c426187631e1a0b4c32d407b803a3b5c425804100963bfc03481611cba3b7412e92e28097007476b85b30b62010404a88c7100e051c94383e11dc63c64025827700f5025600e8ed702c63bd40b783db001213b403488e50b6216b4295853109861d8c3b88f0d1e321a2c37f810f022e184ca79827f0daa40a40f280970275014e37c81050349007604a8f13003a3c7c017c433074d00760298f05082619e407680531e0a19e401784bf01de220c45d924f1e1a104c0428eff08963314207801d094a0fb2077c0531e0a0254789803b005e12fc209808b1e3e19e404680edac4e3c6204fc67903062f8a04ac03b005e12fc00484e71e1a493c4608889011a3c640088f1f0c0e0f5a046c60107ad014e01d802f097e00240248f1f00a63c4c00884e71e323c3402cc6011792493a029c41f074d00ce20985b300a500be0178f13082616cc26b80331e32021477f80539c3e38ac20f844b1e0900ce01d802f1e26135c2d985ad005600cc71e8e2b163215bc71f82ff1bc500ce0048613082614dc0b08f051dba107c024849f1e3e1b8402c402f89b6104c004803b00663bfc0298f1f0f8200bc0428f18805f185c3709413005d02160738ea680a7012478284130b6616bc2d68e2b1c7638f42a2854d0b8656bc2898c188067104c22880331e3e012478281eb089618d46558084806700242d687c103c638f2017c6e105260d1c00bc6770215002600484d900a603b4019808d002e030c7b04017802e00cc88d802f001200ec02490cd012a1efc85680f7222a056c7ee8147100e08a2046c009013e00ec04680fe813f03b40298017013e030c7b6409f8012182c219809f11c222241e8409381863d9a029c00901da00cc0178127002e3c7c789843309be08c404988dd007a201c4478edd01be3c140908ee3028e3bfc02985371e3103b6019800901da03cc26f80ee81e703d401740ef824e005c0048f1f086600ac0298f1881db00bc09380f51e250236305808c813f10cc11840938012182c09380171e3e3c4c046c43301da08c203ac5b30b6216b429588c71196201c444816480ab03d402a8379037a00542278110806700bc01980f5110e01d400484d9002e3db40468f5101be226c75d408d80121364017803301ea239401f809506f21efc0958f4b09e63d6c28681f080eb002426c802f006603d42d885ad00ea222446580ef0a5500ce0178127002e002478f80331dae00ec27280491e0a027c78c808d0a8a07d45c28cb91dd2024c76e82a31c29024e30a81270b5e00ac13c8121043e17b477182d71b5e32741208d6c811b049c0048ed700763b14786404981be226c90f4033824e00cc76e8127001213640468f0d002e3c7c3028ef50eda024c4418889111e244c06f871f00923c12049c00909b22182046c03d024e005c78f8009099a0232019c12700663c34093809306523bea049c009099a345445d8919024e005c78f8605225900ce09384e90652024c0198f04812700bc2a286d5170a09a2019c009024e005c78f8efb0f4e16bc2d68421006639b473994dd1cdd00be00484d90286002400b83f7024e104c0178467074e024c1cf8421074615140fa95e308d217bc151893f1c2a01da077c16300a9024e01e808d9a2a05d47b9402f824e104c02382230286002400b83f70c0a16bc0a7807702da0e7c077818f037606bc0e181a30bb21e9c3b38495023200bc3ab8093074611a421082a7011903be11183a708420e8c04a837901de03cc05081f30d8d05b602385af1a2a22ec83089190746384404a93cb0bb1053e09384130286002406180690056360427f839f029e11b20a1c009002e0fdc093841309fa050c21984cb04620e7c46e88e1111e222406f849f27360e8c2338077012a088c061810f0d8e02820b4c5af1c45049e04c8126813b027415485070101051e2d985b115f1050e26a8008824f00dc07fc017001213642d885ad1a22222446585290eda41c2021c0e7024d00d62d985af0b62398c73284a51cc100ce26c8008802f010c01a8009028e005c019860b09b20544789841f00a63c643708059093e57bc76e40598b5e16b44418889111e2384203818d0b0d014e2d885ad0ed214a4464896c8067002401a8043028e00cc0298147002e182c02c84d902d2101c77482270cf636ec35580ff028505a62d985b1113a223c448888302cb20d41f0414780b2104a029c0591dfd00ce00b8147001200d4019804302ca0ad414a863500b23c3449c8d1500a622fc3ce889f0d9e101c0ce8ee882cb016476b41478dba4832029c00909b200d43788d151176246421c80531e31016630584d902a1010e0b883a3001200d478280331ea2010c866803709b2027c8698ec50dc20164863856d11ae22a2021c43509be051a019c171006a002402181650066139404fc5b10b5a027a0b2c04303023c140b288471142101c774867b003605b449786191db90596272803b01ee3bfc2d785b10b5a23042688f0d03361b7400d83a702ca107c7898547010a0a44281816907d5066e48984e50d521e7449d4043830216c42d684dd00863c1478c86110dc2589c6dd87ab1dd21d8c2038ef51142065e0b588cb0a59)))) (q (q (ReplayFast.packedGroup 6 0xc42d98e61006a13c204ac01d0132014c0218033011616cc0598095014e445404290ad08961bcc7c685151c55029e019941900a600742d785b1086a066461d8c3f0a2a30f204ac053003a00dc2d785ad014e446c89480950b920232059c053008600cc04580090b5e16b404f80a722360254059409f80c2027ca1788e48177180400e803701ce0f52029c0310155010e0188053008602ae26d84d31ec1010e00e8053008602ac80c888f110617da055c053008600c400e85af0b5a43347a880ab033202ce2c488e111122202029c01d026200cc029858d0b16022c00e85b3015602cc86c84371cc2120460c40b3806602ac029858b0b6638ac01980530b1a022c24086a880a7007400485b30b5e16c405980bb084610dc86c86170f82034474f8e9300a64d0c3a982b881a30074045804b006502ee019808b003a16bc736804b8b32012a059c01d0b5e02ac2118e22815700c426d8f50806716b4712801d006602ac2d68d06806700cc2d68c30812b00c400e8f6d0332446a019c5ad006602540538e24812b00c401981cd001216bc2d686170f861aac16c8679294e02ca019c5af0b5a393c0048033020a164c5c688a500a71f0430b86bb00c2382415040338b5a49bc2c98e25006200742d68423086e43647b685450afe38f2018c08b0066044405d80330062014c0218009003a108c21b90d90f8236542d48095171a070400c861701aa156c1f480d081ab1f0430b81c10032194c3a986ff0a8e1ff4085877a80a700cc02940bb812a00cc01880090b6216b427684eb0086154c2aa87dd03ce54ec73b40b3808639f204ac5af0b5a393c019c031001216bc01984ed0086388c2d885151c41010e00e8423086a4332019c031003a00240218423086e10d486c90cd065a420c04580090f8200c4193902f0c2e04742d8803309022c2cac98b0f057203547ff875306ea3742021c08b003a16cc2d78e1d1c46120c021858f06d9010e04585b31c3a120c00e941906d900c62d780310086029c7118095001202cc1968e70816700c402180a701e60074004832d065e24841cc8f890176426204ac0310086029c029c5ad1c49010e018808b0012185c33c804309d6014c01688e5012a24b40bd81df0896171c08840958b6216b4723802d011600742d985b10902506404a4053801219e458587410011010e00486790c2e010c37f94411cce0cb42a7801903ae1e0c9064043811600240188053089a010c5c686790c2e02cc3e187b70032075a059c08b001200c4029844d008619e430b85ad0d462f8c36586fd03220afa029c6790c2e24c435540438116002424080b28063022c00484ed17c203dc226844b00a6120401880ff0f8219e45854031803a10dc0048e1f098605a4854854b0b1a010c018910081ff00241978be1003a3ec4883832d0986068484c40538b6216b4723808b01ee112c226800917c213b4079801d02b20b1489187dd065a061400c8053086e300a029c08b089a00242d785ad220e014c30984c3034e102475240f7801213b45f080ff01ee4dec2d98159058a448c37d9029065a0cbc14f8d1b1a4a14945b140ff81fe0416088808a81ff022c1d08cab0b860036006829880a7007401b9107208644a402984c32816023207bc5b30b6238b2079c3270011029e00e8437086a446a045c01d011602641fb408b8012022c03b801d0b5e16c4193849501e61764053839f020a130c24e88c5109603fa077c05d2a61029e04580ef01e6006400487c10c2e01dc27686ff1cce03dc7648547014e13fa07fc32f08ce0adc49540f380120cb403b40ef826a0e9a045c01d006e16bc2d680f307ee10dc07784fd09c205f40454043803a00dc02140ef89b60024077839f09ce007407983f7086e181c2d781510746151473640f3801203bc1cf86ff003a16c42d680ff09ce03cc81483a30ec6108c80c846d1142136c0cb40ff803a00dc2d785ad026a13f427081990b12238487040f78c02002400e80f30bd60e8a079c67919d6009442a40ef803a00dc00484cf249e2304444893d07ee185c07787c1074e108c1d1837b00c2023427f40ef899e493c45f88df003a16bc2d6813524c613f204fc6130cf2027c1bd87190f6e086a053c7f90215025e13b821e812b311c73180a71655012e2d985af0b1630bc7178e230906029c58e403d82f60b1434c403380121c3c3ec85b30b5e07640e987d50b5a38bc7188e2b0b1e16346148e3716ce0ea46f0401d803a3b5c00480ef003a3b5c00480331e1a02542d7860f007a0f5c44188bb10da0c9c7774033812a012c77f801d1dae0024197832d1dba00640198f13012e223c44188608067007476b800909d6025402580331dfd02562698f1309863c340258eff003a3b5c004832d0032025c451884b08260cbc77a8edd10724b8c78c825d0c2618b4169865e8097007476b80090096224c44f8095097e134c2618f131e1a0cb437f80190daa3c1406f84071e3e3ba430b87c1205219ec1239592812b012c4038883012903be1978edc8097012c00e8ed7028e4a1c7718f1904ee09ba076c5cd08b2231a025c04b1e26134c0b185b10b5a14044658889012b218476e801d1dae01ee19780088097012c77f806911ca16bc2d8807b1e32180404a88c71196223c45d8889012e3c3426183d7000a127204bc01d1dae002434586ff1cce) (q (ReplayFast.packedGroup 6 0x7411c813d049e08f43e6401d801e005c1d9822102f20034472833b102e0b5412687a10e05005e006801d0766005c007401d84fa003400783b311ca007419d8333102e05040d581f905aa4ddc031824b027d007600e800d001e094c1d98029047201f42e98dbb26ed00a60238f6b0206131c161828926ed00762ca890b105e1aba00bd497286a04440c385170f950046086814a801f003c1d9826d1021003e008800f026e2042007c00f0766003419a833b292246a45eb84c7037650e415983b3067652448d4800d03de0b1a007c3b3001a239400781e903c207bc0088017058e072200bc08f076606fc381817700be1ada008c3b30021003e1d9800f002301140ee400f801a2394007881102a60962007c91f001b003c07a800c801f003c2ce949700dd003e1088069102201ac1d98670801b01a4a4b800d0b3a1c22006c211001a03ec1d99340801b005c06c80b9005a003400780110fae0074ae88315281900760168224802f0844050806b001e02dc05c802d001a00441388801005201a4a4b83b3175616744134011a92e17cc2f2822300321d6c9fa86a70386371414589d7139627643a689ce801f003401680a1002217cc2f282230eb61a9c14589c6801b08440169497001a003c0508af10023005c0d681c300d6036c05b80b904221b1c13881f3068a4dfc008401780d6036c05b80b904220064014880104e22eac1a2859500234fbc08385e71fc9003ea4b8214801b03ec06d8214801707dc4c8400980c21fec4bf80090dc21b7401682e326ee4f1407080fc801300b406086e10dba002402380bf0ef6247c57a8e99002a0b7c0884009805a3dac36e803f12fe095414b40058c26090c2fc4003800a002400184ff001e05ac2364003801600240068003000a136c01d85ad01ea114401a81630402003c7d590d3024201240fe912921aa006c42b8c7101d23ab44b1400f800a136c01d85b10b5a41bc046400b8012001426d800b11fa13fa005c00d0006001426d80f5006a058c0184009801a00fc015800300ba01e4002811d036a391426082771966548c2d6801b18e1000e001800509b600247c7803102d64142004c003000a136c01d80090b6216b4195907d20a205ac29588cf119620a4444800f011a0f5c85690b10c0e0042002c0050016003400484eb0dfe5104061810f008a01a45668837035206cc1b287d702ba0202005c077003a000c7a58077001a16b401a800b1ece058429b8cb31c8a056c7958f512a4613047988aaf0d961b840ff8f6c8017003403b80031e9600d402e803f11ca001400485b10b5a002c25f80ab023602b441580151c8e044422981ce8017180400680031e9600d40b185b10b5a14ac01888cb1e5624140908f3f18923cc2002c003001a16bc2d885ad00163d6c7a584c3006600d40b180170a5600141d588c6806b017457a40338016007403b40318b6216b48378860802f16c42d684c30a5616bc2d888c7119622ec44483710935002e006800b00f6119c07a88850006003407a807b01de3e3a005c00d008a005c00580830179002e00190a9073e01740054017841a0032005d5e50019000e001800d002e002c27f80f50125005e00585b10b5a18043119287112a201c46588ff002e01dc2368771189250c429884a104ba058c1374017801a03d4943880711fe188c00580171e7e1dc4ae5401781860032005c0030b6616c42d684db010a41ac0b5852b01da01d2001c0090006002c37f803107ee018400b87c3006600643fc401790ca3a1400b403383061edc08540178ff2184c7e380170bf100c6004800b0dfe184c1ed800d003a239406080311ebe04943fe82de803b03d4006400b8006002c883806100160e7c0048613001a25fc4ae864b20123e7c01c8fd68007002c006801d073e000c1d390c70866015487d401d803a000c1d1800d005606c200ec0090dfe00ac47286890c260f6c006801d0062373c1bc8195171650f409d94f2806300341ed802b00121bfc01880332c72044c4128956806700ac0068033011e02440e787a080673d7c006403191ca00fca2080af10de52e40d481b311ee015c078401d801a056c0058009097e139c30383a7086600747ee803b248e051a00ec01d00123d6c2738f60803b002427684eb21f5000e2d985b10c0e108406f8003111e0f8444181b8801716cc2d785b10986007424e849b000a002a00ec5b30b6222f4460889111120f7c1f085cd10690036018800d0096007401b85b30b5e16c42618033093a126c005c00b0ba2491c1f04033801a012c01884c3003a00dc2d985b1117a230444888891e9e0f7a018c00d009600240458043006a00cc2e1805300623d6c26d8085007a4402006c08b008600d401985c308960e84655800c809700240458043006a00cc2e180530062007401b8f4b009642a426d80592161014e2a28cb9059d012e0188f4b09b6002401ec6130066022c01a801d0b5e00f40258e3a807b00cc01a8043001216c42c5858d0a8a28ec01e8e388023004485b4035806a007401880951ec210d40b440358062025402980430066022c00e8009014e3d9c04f8f6d0c0e24f44418807006a3d2c03a814702c6025c79840358062025400e8f61086a010c045844b0069029e00e8031012a3d8421a8053008600cc04585b30b6202ec70f8f4b0a2a112c716403580a6) (ReplayFast.packedGroup 6 0x8639e81930b560084879873d0b56064c33c88e5048e120437086cb0cf2112c22680230c32006c14d4023804610d48a7918110b64622011d24125b6216c97940219b42044464187a0803f030448f801515e9006606380650389002600481288027235400980e10ac654c2009c019002e09f49bb82d5049a54c4096809b0439002e005812880233434683822f19d9002e005801b002609f46fe823f002e008c0088069003e2d7c6858027072e1f4429284ae803f002c09740138016006c00f827d002e008c9e78dfd049a08fca4c80d9002201a4016875b005601c46848ced1a1a009c097905f072e0e74223821901ea337434e82850025007e00d801e8017006c005801f80d22d7a005c00b00561bd2005c01704fa37f4126949901b2008c3ad800b003e0844105875304c1007e00b875b01b2002c0348833002608640374013810e1b1a005c4af002e09f46fe824f049a52640118011002e01a4016801b040600ac0388d0906aa007c82f811f01f203d45f9869d0d9a09aa003c00b0f8e1f043be800700260db4060847722fe342c61a83a51bd9004e3e0800b0efa01a400985970e35004e03487c100161df4411400b8f7a086c308800b00c2004c010849102220134012c82f0251004e3ce87c10f8e1ef410d861100161d8c009802500320184010826701d611d2012c01f18f24bba009c0250f7a086c308800b0f820b6c46b82bb002500963de821b0c22002c31d87c10aba1a242cb85910b3a009427482db11ae018407181fb08b6099c97392d909f6391c6168e49014a38b2012c5910f7a086c308800b0f8e1f0446b84f31f460cd2010c7c10efa165c3e387c1088a235c01080610ada12d40658b0680431f043e38019005a15b412b8597051e1d4c22282b10027032c257400b8cc2001432d400980121934002802d00161d543bc82ad282e0a7403f400b8012001435e802d00fe0f74044818b05a90026a45800b0012522c35e80250bce204c33d83630bbe17bc3cb802d11ca004c0f48677278a1df40108393053a03843749531005a0cc44ab82508013002401688e5048e522a004c0090d7a522c2f3867b10260f941b14009a9161af401285e70bbe17bc3cb80dd01c207840f4867b105e002401688e50dd21c0c0144025805a2394123401f804a026489e803123ce007c1d3842100aa479200fc01f23d200bc8f64031803e47b421683a6804b47b400fc27d002e007c308802b04ee00146dd82d121a9007e1d391eb004a479c0ea801e804b0094018800b01ad00c68f58025005a1b2c00d822b074e005c8e1827b10b6016c8f180671e86355422991e5084644f4428813915e900961d386a9040e44f4211843523ca47a433c86a70c32380200fc42f083244f40d891e4803b0e744764017814208d2009c2a504750036084802d11ca005c00685ef048d003600b802d11ca00342f38246801b004c00b802d11ca06243bd87550ea61f7400e800910221df445a8025003e00343c5848f03d20784014c1c70246044200fc01700261df400e8009102248641958237003e1054384401f800e007cb1c81e31abd009600986f4803b004c3be80131022005c01688e5065e09ec14b86bd049e090c40b878a802f0b24009c0050e7d00460269498801f00b40094005874e19640698029000a09a4008801b00c2003c00b84e7003a00947f1851f0a8a057c2e18cb9013900960028011003619640698269001e005c2738061005a00747f1851f27ba09dc0608db9009e498200ec01b002e195432c802d11ca09dc039801d0a3612f40128216803b23945a988f311a9005e32c8adb115a13041fd400f8caa1964030864f005a2394274893f021e22a436a8adb0f2215240aa816f001e0792002c01b0cb201840028031003a00cc13b8035120e005a01ac041005a49840a2876d026622bc4b8403389e600c200ec01d09e5001600d8005006319643278adb115a0fec4b19122800b193c014802d11ca196406980050486004400d82790caa018412e84bf09da00c42e1859727ba09dc0199443002d00ce01680c11f8a4984178816b0bf602d408082ef00660a34190840080672fcc0b381150982524c05840318052044401688d504ee548a014c6590491007601680c2802300b400e80c30022007413b80410cb2034c0308031005225143c380d68063134c26c80c5237100a600d86590051007600d8659003a0c1c27b8029915a00b42e3827703c24e0442b401d84ee0044016803f1f5a005a008c659002209dc00bd3c501ad004e00380c080230184327861316ee034c1219442801f0b840544007800e1d0439a949710e1003613d805b12c9000e00181da800f005c007800d11ca001c2ca859d0026070400d90d504fa215c47380110d421a7c3de813703ae0f2c24b89a70195004e006801721aa001c2ce800f292e0ecc01480110062004c051401185122a5c0084007800e0074014c3b3067500768d483b3000e00a400b801d001a08840e683351ed60a0a014c007002e003c00688e52352186486a827d07ea1a7c15e916706b10076a1c83b12a820732003c007001a005c86a4007802e003c00688e5292e0074014803101461b9400380330652004e009811080671b9413d83f500b6259410282f48063003c47380d2805301843e4401d8f1e032200bc017001e003447283b32352))) (q (ReplayFast.packedGroup 3 0x33b41048d0d0fee1a242238bf306da1614a5a81d119ba3414a4e858b0245002600d800919da2b542238d0717e634343fb806d074d0026004876502fe0eb4094801b19da2b546838d0d0fee0e9c2398579001a3ab41558013067600643c5400d800a1dda004c011001204a400d88e5074e00740889523049a03946768d071a1a33743ff839d1ade23b42b2800c803b0044002812902ae006c3c28ced050e341c686801d19b90046094801b08ca008a004c12900360024008802388be4c9a008c00502521e140ab801b00210026002812902ae006c232800900230a1c0088bf280431cf4010804d004a00842d5942f0221) (q (ReplayFast.packedGroup 2 0xe9c00d8ced1a1a3ab43fb800d042600041cb839d19ba004c00f954a8003006c002812902ae333c00a8b5f02920d541098ad51d7e33fc0668ced04121af437283b9079221ec43e8869000605cc02880010c8e08fc013814d1c12340a000c0050d96006c12e83ad05564b4c96580132472033c000400d95aa) (ReplayFast.packedGroup 1 0x2c8798017000a04a40ab86bd0036000437288e7001e0a1c1d380070041000609486bd000a00243728ebf210a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38831 : (runProg 6 (evenMask 217) (s38831,get4 s38831 0) p38831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h44 h68 h86 h88 h90 h92 h96 h100 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3273 63),Z6320,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4470 u96 96),Z7144,(R u15 Z762 15)⟩,⟨(R Z1893 u33 33),(R Z5091 u96 96),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5729 u96 96),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R (R u68 Z193 68) u100 100),Z3620,Z6502,(R (R u68 Z193 68) u100 100)⟩,⟨Z1046,Z4668,Z7345,Z1046⟩,⟨Z2064,Z5244,Z2064,Z2064⟩,⟨(R u113 Z2743 113),(R Z5809 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,Z6663,(R u1 Z415 1)⟩,⟨(R u24 Z1203 24),(R (R (R Z4849 u36 36) u96 96) u100 100),Z7699,(R u24 Z1203 24)⟩,⟨(R u44 Z2198 44),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2947 113),Z6068,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4092,(R Z6973 u92 92),(R u79 Z648 79)⟩,⟨Z1478,Z4986,Z1478,Z1478⟩,⟨Z2366,Z5491,Z2366,Z2366⟩,⟨(R u63 Z3127 63),Z6184,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3403,Z6348,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4522 u96 96),(R Z7190 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1930 34),(R Z5145 u96 96),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 Z2596 49),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3666,Z6572,Z244⟩,⟨Z1082,Z4720,Z7442,Z1082⟩,⟨(R Z2108 u33 33),(R (R Z5274 u36 36) u100 100),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2790,Z5839,Z2790,Z2790⟩⟩,⟨⟨Z481,Z3848,Z6699,Z481⟩,⟨(R u90 Z1321 90),(R (R Z4865 u36 36) u100 100),Z7806,(R u90 Z1321 90)⟩,⟨(R u44 Z2254 44),(R Z5393 u86 86),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z2990 u26 26),Z6096,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z694,(R Z4146 u96 96),Z7007,Z694⟩,⟨Z1509,(R (R Z5014 u36 36) u100 100),Z1509,Z1509⟩,⟨(R Z2396 u102 102),(R Z5601 u96 96),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3184,Z6212,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,Z6442,(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,(R (R Z4568 u36 36) u100 100),(R Z7234 u92 92),Z922⟩,⟨Z1980,(R Z5161 u102 102),Z1980,Z1980⟩,⟨(R Z2668 u36 36),(R (R Z5772 u36 36) u100 100),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3703,Z6603,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),(R Z4768 u86 86),Z7617,(R u24 Z1130 24)⟩,⟨(R u44 Z2137 44),(R Z5320 u86 86),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z2847 127),Z5871,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3885,Z6893,(R u90 Z502 90)⟩,⟨Z1344,Z4914,Z1344,Z1344⟩,⟨Z2319,(R Z5415 u86 86),Z2319,Z2319⟩,⟨(R u90 Z3010 90),(R Z6124 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z716,(R Z4266 u86 86),Z7040,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5034,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z5647,Z2478,Z2478⟩,⟨Z3220,Z6244,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R Z6470 u92 92),(R u65 Z127 65)⟩,⟨Z972,(R Z4600 u102 102),Z7268,Z972⟩,⟨Z2028,(R (R Z5197 u86 86) u96 96),Z2028,Z2028⟩,⟨(R Z2697 u100 100),(R Z5789 u102 102),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,Z6630,(R u79 Z343 79)⟩,⟨(R u24 Z1187 24),(R Z4796 u86 86),(R Z7664 u92 92),(R u24 Z1187 24)⟩,⟨(R u34 Z2154 34),(R Z5356 u86 86),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2897,Z6038,Z2897,Z2897⟩⟩,⟨⟨Z562,Z4038,Z6917,Z562⟩,⟨Z1401,(R (R Z4943 u86 86) u102 102),Z1401,Z1401⟩,⟨Z2350,(R Z5459 u96 96),Z2350,Z2350⟩,⟨Z3068,Z6155,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z744 79),(R Z4306 u86 86),(R Z7107 u92 92),(R u79 Z744 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z5054,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2527 113),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z6282,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3320,Z6327,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4482,Z7157,(R u15 Z766 15)⟩,⟨Z1911,Z5098,Z1911,Z1911⟩,⟨(R u49 Z2548 49),(R Z5739 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3637,Z6510,(R u1 Z201 1)⟩,⟨Z1065,Z4680,Z7387,Z1065⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5259 u96 96) u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2753,(R Z5813 u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3800,Z6668,(R u65 Z434 65)⟩,⟨Z1235,(R Z4853 u96 96),Z7710,Z1235⟩,⟨Z2235,(R (R (R Z5379 u36 36) u86 86) u100 100),Z2235,Z2235⟩,⟨(R u113 Z2956 113),Z6075,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4104,(R Z6979 u92 92),(R u79 Z659 79)⟩,⟨Z1490,Z4990,Z1490,Z1490⟩,⟨Z2370,Z5499,Z2370,Z2370⟩,⟨(R u127 Z3151 127),Z6191,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6414,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4540 u96 96),Z7199,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R (R Z5149 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u113 Z2621 113),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z263,Z3682,Z6579,Z263⟩,⟨Z1086,(R Z4735 u86 86),Z7472,Z1086⟩,⟨Z2113,(R Z5283 u102 102),Z2113,Z2113⟩,⟨(R (R Z2803 u86 86) u102 102),Z5847,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z485 u26 26),Z3866,Z6703,(R Z485 u26 26)⟩,⟨(R u90 Z1331 90),(R Z4873 u102 102),Z7828,(R u90 Z1331 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5397 u86 86),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u90 Z2995 90),Z6102,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z702,Z4164,Z7014,Z702⟩,⟨Z1516,(R (R Z5019 u36 36) u100 100),Z1516,Z1516⟩,⟨(R Z2400 u102 102),(R Z5607 u96 96),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3196,Z6222,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z6448,(R u65 Z69 65)⟩,⟨Z941,(R (R Z4576 u36 36) u100 100),Z7239,Z941⟩,⟨Z2001,Z5169,Z2001,Z2001⟩,⟨(R Z2672 u36 36),(R (R Z5776 u36 36) u100 100),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3726,Z6608,(R u15 Z305 15)⟩,⟨Z1168,(R Z4775 u102 102),Z7632,Z1168⟩,⟨(R u34 Z2141 34),(R Z5325 u86 86),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2855,Z5891,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),(R Z3986 u86 86),Z6901,(R u15 Z518 15)⟩,⟨Z1366,(R Z4921 u86 86),Z1366,Z1366⟩,⟨Z2328,(R Z5434 u102 102),Z2328,Z2328⟩,⟨(R u63 Z3024 63),Z6134,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z720,(R (R (R Z4276 u36 36) u86 86) u100 100),Z7047,Z720⟩,⟨Z1629,Z5038,Z1629,Z1629⟩,⟨(R Z2504 u128 128),(R (R Z5654 u96 96) u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3224 u128 128),Z6260,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3575,(R Z6482 u92 92),(R u68 Z172 68)⟩,⟨Z979,(R Z4616 u102 102),Z7276,Z979⟩,⟨Z2033,(R Z5204 u86 86),Z2033,Z2033⟩,⟨(R u49 Z2706 49),(R Z5795 u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3760,Z6640,Z353⟩,⟨(R u24 Z1191 24),(R Z4802 u96 96),(R Z7669 u92 92),(R u24 Z1191 24)⟩,⟨Z2169,(R Z5361 u86 86),Z2169,Z2169⟩,⟨(R (R Z2910 u88 88) u128 128),Z6043,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u44 Z578 44),Z4054,Z6933,(R u44 Z578 44)⟩,⟨Z1411,(R Z4949 u86 86),Z1411,Z1411⟩,⟨Z2354,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2354,Z2354⟩,⟨(R u44 Z3085 44),Z6160,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4332 u36 36) u100 100),(R Z7114 u92 92),(R u79 Z748 79)⟩,⟨Z1808,Z5070,Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6290,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3327,Z6338,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z786 79),Z4498,Z7168,(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),Z5120,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2568 113),(R Z5747 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,Z6520,(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),Z4692,(R Z7423 u92 92),(R Z1072 u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5265 u96 96),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2768,Z5817,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3817,Z6672,(R u65 Z446 65)⟩,⟨(R u90 Z1264 90),(R Z4857 u96 96),Z7722,(R u90 Z1264 90)⟩,⟨(R Z2240 u108 108),(R (R Z5385 u86 86) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2966,Z6086,Z2966,Z2966⟩⟩,⟨⟨Z676,Z4114,Z6984,Z676⟩,⟨Z1496,(R (R (R Z5002 u36 36) u96 96) u100 100),Z1496,Z1496⟩,⟨Z2380,Z5506,Z2380,Z2380⟩,⟨(R u127 Z3162 127),Z6200,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6420,Z35⟩,⟨Z887,(R Z4548 u96 96),Z7218,Z887⟩,⟨Z1940,(R (R Z5153 u36 36) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2632 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z270,Z3689,Z6591,Z270⟩,⟨(R u24 Z1090 24),(R (R Z4741 u36 36) u100 100),(R Z7572 u92 92),(R u24 Z1090 24)⟩,⟨Z2125,Z5308,Z2125,Z2125⟩,⟨(R u63 Z2814 63),Z5857,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3875,Z6708,(R u90 Z491 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4890,Z7852,(R (R u90 Z1335 90) u92 92)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5401 u86 86),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3002,Z6107,Z3002,Z3002⟩⟩,⟨⟨Z707,Z4184,Z7025,Z707⟩,⟨Z1536,(R Z5024 u102 102),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5613 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6227,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R Z6459 u92 92),(R u1 Z103 1)⟩,⟨Z952,(R (R Z4584 u36 36) u100 100),Z7244,Z952⟩,⟨Z2009,Z5183,Z2009,Z2009⟩,⟨Z2682,(R (R Z5780 u36 36) u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z318 15),Z3733,Z6618,(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),(R Z4786 u86 86),(R Z7639 u92 92),(R Z1177 u88 88)⟩,⟨Z2146,(R (R Z5343 u86 86) u102 102),Z2146,Z2146⟩,⟨Z2871,Z5943,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z543 79),(R Z4006 u96 96),Z6906,(R u79 Z543 79)⟩,⟨Z1387,Z4931,Z1387,Z1387⟩,⟨Z2339,Z5441,Z2339,Z2339⟩,⟨(R u127 Z3049 127),Z6139,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4286 u86 86),Z7057,(R u15 Z726 15)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),Z5043,(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u49 Z2511 49),(R (R Z5666 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u128 128),Z6267,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3595,(R Z6487 u92 92),(R u68 Z179 68)⟩,⟨(R u24 Z988 24),Z4626,Z7291,(R u24 Z988 24)⟩,⟨Z2044,(R Z5211 u96 96),Z2044,Z2044⟩,⟨(R u49 Z2718 49),(R Z5800 u102 102),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u68 Z386 68),Z3764,Z6647,(R u68 Z386 68)⟩,⟨(R u24 Z1195 24),Z4810,(R Z7677 u92 92),(R u24 Z1195 24)⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5366 u86 86) u96 96),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u49 Z2920 49),Z6052,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4076,Z6942,(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1416 u26 26),(R Z4955 u96 96),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2358,(R (R Z5470 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u44 Z3091 44),Z6166,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z752 79),Z4362,Z7119,(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R (R Z5077 u86 86) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2535 113),(R (R Z5717 u96 96) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z6300,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6343,(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z4512,(R Z7176 u92 92),(R u79 Z793 79)⟩,⟨(R u34 Z1925 34),Z5137,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2574 113),(R Z5751 u96 96),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z6527,(R u65 Z233 65)⟩,⟨(R u24 Z1078 24),Z4710,Z7436,(R u24 Z1078 24)⟩,⟨Z2096,(R (R Z5269 u36 36) u100 100),Z2096,Z2096⟩,⟨Z2775,Z5827,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),Z3842,Z6694,(R u65 Z452 65)⟩,⟨Z1280,(R (R Z4861 u36 36) u100 100),Z7732,Z1280⟩,⟨(R u44 Z2246 44),(R (R Z5389 u86 86) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2986,Z6091,Z2986,Z2986⟩⟩,⟨⟨Z689,Z4130,Z6990,Z689⟩,⟨Z1502,(R Z5010 u96 96),Z1502,Z1502⟩,⟨Z2387,Z5591,Z2387,Z2387⟩,⟨(R u127 Z3166 127),Z6206,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z6434,(R u1 Z43 1)⟩,⟨(R u90 Z905 90),(R (R Z4560 u36 36) u100 100),(R Z7227 u92 92),(R u90 Z905 90)⟩,⟨Z1944,(R Z5157 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2636 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3696,Z6596,Z284⟩,⟨Z1094,(R Z4757 u96 96),Z7587,Z1094⟩,⟨Z2133,(R Z5315 u86 86),Z2133,Z2133⟩,⟨(R u127 Z2837 127),Z5867,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z498,Z3881,Z6884,Z498⟩,⟨(R u90 Z1339 90),Z4902,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2313,(R Z5409 u86 86),Z2313,Z2313⟩,⟨(R u90 Z3006 90),Z6118,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z711,(R Z4210 u96 96),Z7033,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5028 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5623 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,Z6232,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,(R Z6464 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z967,(R Z4593 u102 102),Z7257,Z967⟩,⟨Z2022,Z5191,Z2022,Z2022⟩,⟨Z2691,(R (R Z5784 u36 36) u100 100),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z334 79),Z3739,Z6623,(R u79 Z334 79)⟩,⟨(R u24 Z1183 24),(R Z4792 u86 86),(R Z7653 u92 92),(R u24 Z1183 24)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R Z5351 u86 86),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z2880,Z6032,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z551 79),Z4022,Z6911,(R u79 Z551 79)⟩,⟨(R Z1392 u92 92),(R Z4937 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2345,(R (R (R Z5454 u36 36) u96 96) u100 100),Z2345,Z2345⟩,⟨(R u127 Z3057 127),Z6146,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4298 u86 86),Z7081,(R u15 Z734 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5050,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2520 49),Z5700,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3239 63),Z6272,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3615,(R Z6492 u92 92),(R (R u68 Z189 68) u100 100)⟩,⟨(R u68 Z1012 68),Z4646,(R Z7332 u92 92),(R u68 Z1012 68)⟩,⟨(R Z2051 u36 36),Z5218,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2732 113),(R Z5805 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u68 Z397 68),Z3771,Z6658,(R u68 Z397 68)⟩,⟨(R u24 Z1199 24),Z4835,(R Z7685 u92 92),(R u24 Z1199 24)⟩,⟨Z2189,(R (R Z5371 u86 86) u96 96),Z2189,Z2189⟩,⟨(R u49 Z2932 49),Z6058,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4084 u36 36) u100 100),(R Z6959 u92 92),(R u15 Z634 15)⟩,⟨Z1464,Z4964,Z1464,Z1464⟩,⟨Z2362,(R Z5478 u102 102),Z2362,Z2362⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6172,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4436 u102 102),Z7124,(R u79 Z757 79)⟩,⟨Z1874,(R Z5085 u86 86),Z1874,Z1874⟩,⟨(R u113 Z2540 113),(R (R Z5723 u96 96) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z6308,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3274 63),Z6322,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4474 u36 36) u100 100),Z7146,(R u15 Z763 15)⟩,⟨(R Z1894 u33 33),(R Z5093 u102 102),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2545 49),(R Z5734 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3632,Z6503,Z194⟩,⟨Z1048,Z4672,Z7350,Z1048⟩,⟨Z2065,Z5245,Z2065,Z2065⟩,⟨(R u113 Z2744 113),(R Z5810 u102 102),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3795,Z6664,(R u1 Z424 1)⟩,⟨(R u24 Z1204 24),(R (R Z4850 u96 96) u102 102),Z7703,(R u24 Z1204 24)⟩,⟨Z2229,(R (R (R Z5376 u36 36) u86 86) u100 100),Z2229,Z2229⟩,⟨(R u113 Z2952 113),Z6070,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4096,(R Z6974 u92 92),(R u79 Z656 79)⟩,⟨Z1480,Z4987,Z1480,Z1480⟩,⟨Z2367,Z5493,Z2367,Z2367⟩,⟨(R u63 Z3128 63),(R Z6186 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R Z6402 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4526 u96 96),Z7191,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1931 34),(R Z5146 u96 96),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2597 49),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3670,Z6575,Z247⟩,⟨Z1083,Z4722,Z7443,Z1083⟩,⟨(R Z2109 u33 33),(R (R Z5275 u36 36) u100 100),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2800 u102 102),Z5841,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z482 u26 26),Z3849,Z6700,(R Z482 u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z4866 u36 36) u100 100),Z7807,(R u90 Z1322 90)⟩,⟨(R u44 Z2255 44),(R Z5394 u86 86),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z2991 u26 26),Z6098,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z695,(R (R Z4152 u36 36) u100 100),Z7009,Z695⟩,⟨Z1510,(R (R Z5015 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2397,(R Z5604 u96 96),Z2397,Z2397⟩,⟨Z3190,Z6218,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,Z6443,(R u68 (R u65 Z64 65) 68)⟩,⟨Z925,(R (R Z4570 u36 36) u100 100),(R Z7235 u92 92),Z925⟩,⟨Z1983,(R Z5163 u102 102),Z1983,Z1983⟩,⟨Z2669,(R (R Z5773 u36 36) u100 100),Z2669,Z2669⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3704,Z6604,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1135 24),Z4769,Z7622,(R u24 Z1135 24)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z5322 u86 86),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u127 Z2849 127),Z5872,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3886,Z6895,(R u90 Z504 90)⟩,⟨Z1345,Z4916,Z1345,Z1345⟩,⟨Z2321,(R Z5416 u86 86),Z2321,Z2321⟩,⟨(R u90 Z3011 90),Z6126,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z717,(R (R Z4270 u86 86) u96 96),(R Z7041 u92 92),Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5035,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2495,Z5648,Z2495,Z2495⟩,⟨Z3221,(R Z6246 u92 92),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R Z6472 u92 92),(R u65 Z128 65)⟩,⟨Z974,(R Z4604 u102 102),Z7270,Z974⟩,⟨Z2029,(R (R (R Z5198 u36 36) u86 86) u100 100),Z2029,Z2029⟩,⟨(R Z2698 u100 100),(R Z5790 u102 102),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3756,Z6631,(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),(R Z4797 u86 86),(R Z7665 u92 92),(R u24 Z1188 24)⟩,⟨Z2155,(R Z5358 u86 86),Z2155,Z2155⟩,⟨(R Z2906 u128 128),Z6039,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z565,Z4040,Z6921,Z565⟩,⟨Z1402,(R Z4944 u86 86),Z1402,Z1402⟩,⟨Z2351,(R Z5460 u96 96),Z2351,Z2351⟩,⟨Z3071,Z6156,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z745 79),(R Z4308 u86 86),(R Z7109 u92 92),(R u79 Z745 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z5056,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2528 113),(R (R (R Z5710 u36 36) u96 96) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),Z6284,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z6328,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4488,Z7159,(R u15 Z767 15)⟩,⟨Z1912,Z5099,Z1912,Z1912⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5740 u96 96),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,Z6512,(R u1 Z206 1)⟩,⟨Z1069,Z4684,Z7395,Z1069⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5260 u96 96),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2756,(R Z5814 u102 102),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z437 65),Z3810,Z6669,(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R Z4854 u96 96),Z7715,(R Z1259 u26 26)⟩,⟨(R Z2236 u108 108),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2958 113),Z6078,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4106,(R Z6980 u92 92),(R u79 Z660 79)⟩,⟨Z1491,(R Z4991 u96 96),Z1491,Z1491⟩,⟨Z2375,Z5500,Z2375,Z2375⟩,⟨(R u127 Z3152 127),Z6192,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,Z6416,(R u65 Z31 65)⟩,⟨Z864,(R Z4542 u96 96),Z7200,Z864⟩,⟨(R u34 Z1935 34),(R (R Z5150 u36 36) u100 100),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2622 113),(R (R Z5761 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z267,Z3684,Z6580,Z267⟩,⟨(R u24 Z1087 24),Z4736,Z7486,(R u24 Z1087 24)⟩,⟨Z2115,Z5299,Z2115,Z2115⟩,⟨(R (R Z2804 u86 86) u102 102),Z5848,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z486,Z3868,Z6704,Z486⟩,⟨(R u90 Z1332 90),Z4877,Z7839,(R u90 Z1332 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5398 u86 86),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z2997,Z6103,Z2997,Z2997⟩⟩,⟨⟨Z704,Z4168,Z7015,Z704⟩,⟨Z1520,(R Z5021 u102 102),Z1520,Z1520⟩,⟨Z2401,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2401,Z2401⟩,⟨Z3197,Z6223,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z6450 u92 92),Z88⟩,⟨Z948,(R (R Z4578 u36 36) u100 100),Z7240,Z948⟩,⟨Z2004,Z5170,Z2004,Z2004⟩,⟨(R Z2673 u36 36),(R (R Z5777 u36 36) u100 100),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3729,Z6614,(R u15 Z308 15)⟩,⟨Z1171,Z4776,(R Z7634 u92 92),Z1171⟩,⟨Z2142,(R Z5326 u86 86),Z2142,Z2142⟩,⟨Z2859,Z5918,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),(R Z3988 u86 86),Z6902,(R u15 Z519 15)⟩,⟨Z1367,Z4924,Z1367,Z1367⟩,⟨Z2329,Z5436,Z2329,Z2329⟩,⟨(R u63 Z3025 63),Z6135,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z721,(R (R Z4278 u86 86) u102 102),Z7050,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5039,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5659 u96 96),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R Z3225 u128 128),Z6262,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3578,(R Z6483 u92 92),(R u68 Z173 68)⟩,⟨(R u24 Z981 24),(R Z4617 u102 102),Z7282,(R u24 Z981 24)⟩,⟨Z2034,(R Z5205 u86 86),Z2034,Z2034⟩,⟨(R u49 Z2707 49),(R Z5796 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3761,Z6642,(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),(R (R Z4803 u36 36) u100 100),(R Z7670 u92 92),(R u24 Z1192 24)⟩,⟨Z2172,(R Z5362 u86 86),Z2172,Z2172⟩,⟨(R (R Z2911 u88 88) u128 128),Z6044,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4058 u86 86),(R Z6934 u92 92),(R u44 Z581 44)⟩,⟨Z1412,(R Z4950 u86 86),Z1412,Z1412⟩,⟨Z2355,(R (R Z5465 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3086,Z6162,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z749 79),Z4348,(R Z7115 u92 92),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5073 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2532 113),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6291,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3345,Z6339,(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4500,Z7169,(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),(R (R Z5128 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2569 113),(R Z5748 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,Z6522,(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),Z4696,(R Z7431 u92 92),(R Z1074 u86 86)⟩,⟨Z2083,(R Z5266 u96 96),Z2083,Z2083⟩,⟨Z2769,Z5818,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z6690,(R u65 Z447 65)⟩,⟨(R u90 Z1265 90),(R Z4858 u96 96),Z7728,(R u90 Z1265 90)⟩,⟨Z2241,(R (R Z5386 u86 86) u102 102),Z2241,Z2241⟩,⟨Z2968,Z6087,Z2968,Z2968⟩⟩,⟨⟨Z679,Z4116,Z6985,Z679⟩,⟨Z1497,(R Z5007 u96 96),Z1497,Z1497⟩,⟨Z2381,Z5507,Z2381,Z2381⟩,⟨(R u127 Z3163 127),Z6202,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z6423,(R u1 Z40 1)⟩,⟨(R Z888 u26 26),(R Z4550 u96 96),Z7219,(R Z888 u26 26)⟩,⟨(R u34 Z1941 34),(R (R Z5154 u36 36) u100 100),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2633 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z272,Z3690,Z6592,Z272⟩,⟨(R u24 Z1091 24),Z4748,(R Z7575 u92 92),(R u24 Z1091 24)⟩,⟨Z2128,Z5310,Z2128,Z2128⟩,⟨(R u63 Z2824 63),Z5858,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z495 90),Z3878,Z6710,(R u90 Z495 90)⟩,⟨(R (R u90 Z1336 90) u92 92),Z4895,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5404 u86 86),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3003,Z6108,Z3003,Z3003⟩⟩,⟨⟨Z708,Z4188,Z7026,Z708⟩,⟨(R u90 Z1545 90),(R Z5025 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5614 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3202,Z6228,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z6460 u92 92),(R u1 Z104 1)⟩,⟨Z964,(R (R Z4586 u36 36) u100 100),Z7245,Z964⟩,⟨Z2010,Z5186,Z2010,Z2010⟩,⟨Z2684,(R (R Z5781 u36 36) u100 100),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3735,Z6619,(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R Z4788 u86 86) u96 96),(R Z7640 u92 92),(R Z1179 u88 88)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R Z5345 u86 86),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨(R u24 Z2872 24),Z5947,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4008 u96 96),Z6908,(R u79 Z544 79)⟩,⟨(R Z1388 u92 92),Z4933,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2342,Z5442,Z2342,Z2342⟩,⟨(R u127 Z3050 127),Z6140,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4288 u86 86),Z7067,(R u15 Z730 15)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),Z5045,(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u49 Z2514 49),(R Z5678 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),Z6268,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3596,(R Z6488 u92 92),(R u68 Z181 68)⟩,⟨(R u68 Z999 68),Z4628,Z7292,(R u68 Z999 68)⟩,⟨Z2045,(R (R Z5212 u36 36) u100 100),Z2045,Z2045⟩,⟨(R u49 Z2719 49),(R Z5801 u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3765,Z6648,(R u68 Z390 68)⟩,⟨(R u24 Z1196 24),Z4811,(R Z7682 u92 92),(R u24 Z1196 24)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5367 u86 86) u96 96),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u49 Z2921 49),(R Z6054 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z618,(R Z4078 u96 96),Z6943,Z618⟩,⟨Z1447,(R (R Z4956 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2359,(R (R Z5471 u36 36) u100 100),Z2359,Z2359⟩,⟨Z3099,Z6167,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z753 79),(R Z4428 u96 96),Z7120,(R u79 Z753 79)⟩,⟨Z1817,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2536 113),(R (R Z5720 u96 96) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R Z6302 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z6344,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4514 u36 36) u96 96) u100 100),Z7177,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1927,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1927,Z1927⟩,⟨(R u113 Z2576 113),(R Z5752 u96 96),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3661,Z6528,(R u65 Z237 65)⟩,⟨(R u24 Z1079 24),Z4712,Z7437,(R u24 Z1079 24)⟩,⟨(R Z2104 u33 33),(R (R Z5270 u36 36) u100 100),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2776,Z5833,Z2776,Z2776⟩⟩,⟨⟨Z455,Z3843,Z6695,Z455⟩,⟨Z1287,(R (R Z4862 u36 36) u100 100),Z7774,Z1287⟩,⟨(R u44 Z2248 44),(R Z5390 u86 86),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z2987 u26 26),Z6092,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z690,Z4132,Z6991,Z690⟩,⟨Z1503,(R Z5011 u96 96),Z1503,Z1503⟩,⟨Z2390,Z5596,Z2390,Z2390⟩,⟨Z3175,Z6207,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3464,Z6436,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u90 Z910 90),(R (R Z4562 u36 36) u100 100),(R Z7229 u92 92),(R u90 Z910 90)⟩,⟨Z1948,(R Z5158 u102 102),Z1948,Z1948⟩,⟨Z2647,(R (R Z5769 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨(R Z294 u86 86),Z3697,Z6599,(R Z294 u86 86)⟩,⟨Z1095,(R (R Z4758 u36 36) u100 100),Z7604,Z1095⟩,⟨Z2134,(R (R Z5316 u86 86) u96 96),Z2134,Z2134⟩,⟨(R u127 Z2840 127),Z5868,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3882,Z6886,(R u90 Z499 90)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z4905 u86 86),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2316,(R Z5412 u86 86),Z2316,Z2316⟩,⟨(R u90 Z3007 90),Z6120,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z712,(R (R Z4214 u36 36) u100 100),Z7034,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5636,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3210,Z6234,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3547,(R Z6466 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z969,(R Z4594 u102 102),Z7259,Z969⟩,⟨Z2024,(R Z5193 u86 86),Z2024,Z2024⟩,⟨(R Z2694 u100 100),(R (R Z5785 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,Z6624,(R u79 Z335 79)⟩,⟨(R u24 Z1184 24),(R Z4793 u86 86),(R Z7656 u92 92),(R u24 Z1184 24)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R (R Z5352 u86 86) u96 96),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z2886,Z6034,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z555 79),Z4024,Z6914,(R u79 Z555 79)⟩,⟨Z1393,(R Z4939 u86 86),Z1393,Z1393⟩,⟨Z2347,(R (R Z5455 u96 96) u102 102),Z2347,Z2347⟩,⟨(R u127 Z3061 127),Z6147,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4300 u86 86),(R Z7095 u92 92),(R u15 Z741 15)⟩,⟨Z1765,Z5051,Z1765,Z1765⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5701,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3247 63),Z6278,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3616,Z6497,(R (R u68 Z190 68) u100 100)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4648,(R Z7336 u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2052 u36 36),Z5219,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2733 113),(R Z5806 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3773,Z6659,(R Z403 u88 88)⟩,⟨(R u24 Z1200 24),Z4836,(R Z7686 u92 92),(R u24 Z1200 24)⟩,⟨(R u44 Z2191 44),(R (R Z5372 u86 86) u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2940 113),Z6059,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4086 u102 102),Z6965,(R u79 Z645 79)⟩,⟨Z1465,(R Z4980 u96 96),Z1465,Z1465⟩,⟨Z2363,Z5484,Z2363,Z2363⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z6174,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z759 15),Z4448,Z7125,(R u15 Z759 15)⟩,⟨Z1879,(R Z5086 u86 86),Z1879,Z1879⟩,⟨Z2541,(R (R Z5724 u96 96) u102 102),Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z6316,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z6323,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z4476 u36 36) u100 100),Z7150,(R u15 Z764 15)⟩,⟨(R Z1896 u33 33),Z5094,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2546 49),(R Z5735 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,Z6504,(R u1 Z195 1)⟩,⟨Z1063,Z4676,Z7351,Z1063⟩,⟨Z2066,(R Z5247 u96 96),Z2066,Z2066⟩,⟨(R u113 Z2745 113),(R Z5811 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3797,Z6666,(R u1 Z426 1)⟩,⟨(R u24 Z1205 24),(R Z4851 u96 96),Z7704,(R u24 Z1205 24)⟩,⟨Z2230,(R (R (R Z5377 u36 36) u86 86) u100 100),Z2230,Z2230⟩,⟨(R u113 Z2953 113),Z6071,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4098,(R Z6975 u92 92),(R u79 Z657 79)⟩,⟨Z1481,Z4988,Z1481,Z1481⟩,⟨Z2368,Z5494,Z2368,Z2368⟩,⟨(R u63 Z3136 63),(R Z6188 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z6406,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4534 u96 96),Z7194,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,(R Z5147 u96 96),Z1932,Z1932⟩,⟨(R u49 Z2598 49),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z261,Z3675,Z6576,Z261⟩,⟨Z1084,Z4724,Z7466,Z1084⟩,⟨Z2110,(R Z5277 u102 102),Z2110,Z2110⟩,⟨(R Z2801 u86 86),Z5843,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z483 u26 26),Z3854,Z6701,(R Z483 u26 26)⟩,⟨(R u90 Z1323 90),(R (R Z4867 u36 36) u100 100),Z7813,(R u90 Z1323 90)⟩,⟨(R u44 Z2258 44),(R Z5395 u86 86),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z2992,Z6099,Z2992,Z2992⟩⟩,⟨⟨Z696,(R Z4156 u102 102),Z7010,Z696⟩,⟨Z1514,(R (R Z5017 u36 36) u100 100),Z1514,Z1514⟩,⟨(R Z2398 u102 102),(R Z5605 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,Z6219,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z6444,(R u65 Z66 65)⟩,⟨Z939,(R (R Z4572 u36 36) u100 100),(R Z7236 u92 92),Z939⟩,⟨Z1990,(R Z5164 u102 102),Z1990,Z1990⟩,⟨(R Z2670 u36 36),(R (R Z5774 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3706,Z6606,(R (R Z299 u86 86) u102 102)⟩,⟨Z1155,(R Z4773 u96 96),Z7629,Z1155⟩,⟨(R u44 Z2139 44),(R Z5323 u86 86),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z2850 127),Z5887,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z507,Z3976,Z6899,Z507⟩,⟨Z1355,Z4917,Z1355,Z1355⟩,⟨Z2326,(R Z5417 u86 86),Z2326,Z2326⟩,⟨Z3012,Z6127,Z3012,Z3012⟩⟩,⟨⟨Z718,(R (R Z4272 u86 86) u96 96),Z7042,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5036,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5650,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3222,(R Z6248 u92 92),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R Z6478 u92 92),(R u65 Z129 65)⟩,⟨(R u24 Z975 24),(R Z4608 u102 102),Z7274,(R u24 Z975 24)⟩,⟨Z2030,(R (R Z5199 u86 86) u102 102),Z2030,Z2030⟩,⟨(R Z2699 u100 100),(R Z5791 u102 102),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3758,Z6632,(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),(R Z4798 u86 86),(R Z7666 u92 92),(R u24 Z1189 24)⟩,⟨(R u34 Z2156 34),(R Z5359 u86 86),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6040,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u44 Z569 44),Z4044,Z6929,(R u44 Z569 44)⟩,⟨Z1403,(R Z4945 u86 86),Z1403,Z1403⟩,⟨Z2352,(R Z5461 u96 96),Z2352,Z2352⟩,⟨Z3075,Z6158,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z746 79),(R Z4312 u86 86),(R Z7110 u92 92),(R u79 Z746 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5058,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2529 113),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6286,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3324,Z6334,(R u1 Z10 1)⟩,⟨(R u15 Z768 15),Z4492,Z7161,(R u15 Z768 15)⟩,⟨Z1913,Z5101,Z1913,Z1913⟩,⟨(R u49 Z2550 49),(R Z5743 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,Z6518,(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),Z4686,Z7412,(R Z1070 u86 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5263 u96 96),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2761,(R Z5815 u102 102),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z440 65),Z3813,Z6670,(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R Z4855 u96 96),Z7716,(R Z1260 u26 26)⟩,⟨(R Z2237 u108 108),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2961,Z6079,Z2961,Z2961⟩⟩,⟨⟨Z669,Z4108,(R Z6981 u92 92),Z669⟩,⟨Z1494,Z4997,Z1494,Z1494⟩,⟨Z2377,Z5503,Z2377,Z2377⟩,⟨(R u127 Z3153 127),Z6198,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z6418,(R u65 Z32 65)⟩,⟨(R Z885 u26 26),(R Z4544 u96 96),Z7201,(R Z885 u26 26)⟩,⟨(R u34 Z1936 34),(R (R Z5151 u36 36) u100 100),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2623 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z268,Z3686,Z6587,Z268⟩,⟨(R u24 Z1088 24),Z4738,(R Z7567 u92 92),(R u24 Z1088 24)⟩,⟨Z2121,Z5301,Z2121,Z2121⟩,⟨(R (R Z2805 u86 86) u102 102),Z5851,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z488 90),Z3873,Z6706,(R u90 Z488 90)⟩,⟨(R u90 Z1333 90),Z4880,Z7842,(R u90 Z1333 90)⟩,⟨(R u44 Z2265 44),(R Z5399 u86 86),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u90 Z2998 90),Z6104,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z705,Z4172,Z7018,Z705⟩,⟨(R u90 Z1532 90),(R Z5022 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5609 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,Z6224,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R Z6452 u92 92),(R u1 Z100 1)⟩,⟨Z949,(R (R Z4580 u36 36) u100 100),Z7241,Z949⟩,⟨Z2006,Z5173,Z2006,Z2006⟩,⟨Z2678,(R (R Z5778 u36 36) u100 100),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z309 15),Z3730,Z6615,(R u15 Z309 15)⟩,⟨Z1174,Z4781,(R Z7635 u92 92),Z1174⟩,⟨(R u34 Z2144 34),(R (R Z5341 u86 86) u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2860,Z5939,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z531 15),Z4000,Z6904,(R u15 Z531 15)⟩,⟨Z1381,(R Z4926 u96 96),Z1381,Z1381⟩,⟨Z2330,Z5439,Z2330,Z2330⟩,⟨(R u63 Z3037 63),Z6136,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z722,(R (R Z4280 u86 86) u102 102),Z7051,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R Z5660 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3226 u128 128),Z6264,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3582,(R Z6484 u92 92),(R u68 Z175 68)⟩,⟨(R u24 Z983 24),(R Z4620 u102 102),Z7288,(R u24 Z983 24)⟩,⟨Z2038,(R Z5206 u86 86),Z2038,Z2038⟩,⟨(R u49 Z2712 49),(R Z5797 u102 102),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3762,Z6643,(R Z375 u4 4)⟩,⟨(R u24 Z1193 24),Z4806,(R Z7671 u92 92),(R u24 Z1193 24)⟩,⟨Z2181,(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),Z2181,Z2181⟩,⟨Z2912,Z6050,Z2912,Z2912⟩⟩,⟨⟨(R u68 Z593 68),Z4064,Z6935,(R u68 Z593 68)⟩,⟨Z1413,(R Z4951 u86 86),Z1413,Z1413⟩,⟨Z2356,(R (R Z5468 u36 36) u100 100),Z2356,Z2356⟩,⟨(R u44 Z3087 44),Z6163,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z750 79),Z4354,(R Z7116 u92 92),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5075 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2533 113),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),Z6292,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z6340,(R u65 Z20 65)⟩,⟨(R u79 Z789 79),Z4502,Z7171,(R u79 Z789 79)⟩,⟨(R Z1922 u102 102),(R Z5129 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2571 113),(R Z5749 u96 96),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z6524,(R u65 Z227 65)⟩,⟨Z1075,Z4704,(R Z7432 u92 92),Z1075⟩,⟨Z2084,(R Z5267 u96 96),Z2084,Z2084⟩,⟨Z2773,Z5824,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z6691,(R u65 Z449 65)⟩,⟨(R u90 Z1267 90),(R (R (R Z4859 u36 36) u100 100) u102 102),Z7730,(R u90 Z1267 90)⟩,⟨(R u44 Z2243 44),(R (R Z5387 u86 86) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2976,Z6088,Z2976,Z2976⟩⟩,⟨⟨Z682,Z4120,Z6986,Z682⟩,⟨Z1499,(R Z5008 u96 96),Z1499,Z1499⟩,⟨Z2384,(R Z5587 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3164 127),Z6203,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z6424,(R u1 Z41 1)⟩,⟨(R Z889 u26 26),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7221,(R Z889 u26 26)⟩,⟨(R u34 Z1942 34),(R (R Z5155 u36 36) u100 100),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2634 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z273,Z3691,Z6594,Z273⟩,⟨(R u24 Z1092 24),Z4749,(R Z7577 u92 92),(R u24 Z1092 24)⟩,⟨Z2130,Z5311,Z2130,Z2130⟩,⟨(R u63 Z2826 63),Z5859,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z496,Z3879,Z6711,Z496⟩,⟨(R (R u90 Z1337 90) u92 92),Z4898,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2295,(R Z5405 u86 86),Z2295,Z2295⟩,⟨(R u90 Z3004 90),Z6110,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z709,(R Z4190 u86 86),Z7031,Z709⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5026 u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5615 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3203,Z6230,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3519,(R Z6462 u92 92),(R Z113 u4 4)⟩,⟨Z965,(R (R Z4588 u36 36) u100 100),Z7246,Z965⟩,⟨Z2015,Z5187,Z2015,Z2015⟩,⟨Z2686,(R (R Z5782 u36 36) u100 100),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z328 79),Z3737,Z6620,(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7641 u92 92),(R Z1180 u88 88)⟩,⟨(R u44 Z2148 44),(R Z5348 u86 86),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u24 Z2875 24),Z6030,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4010 u36 36) u100 100),Z6909,(R u79 Z545 79)⟩,⟨(R Z1389 u92 92),Z4934,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2343,Z5450,Z2343,Z2343⟩,⟨(R u127 Z3051 127),Z6143,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4292 u86 86),Z7071,(R u15 Z731 15)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),Z5047,(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u49 Z2515 49),(R Z5679 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6270,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3613,(R Z6490 u92 92),(R u68 Z184 68)⟩,⟨Z1000,Z4636,Z7296,Z1000⟩,⟨Z2046,(R Z5213 u102 102),Z2046,Z2046⟩,⟨(R u113 Z2727 113),(R Z5802 u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u68 Z392 68),Z3767,Z6651,(R u68 Z392 68)⟩,⟨(R u24 Z1197 24),(R Z4827 u96 96),(R Z7683 u92 92),(R u24 Z1197 24)⟩,⟨(R Z2187 u98 98),(R (R Z5369 u86 86) u96 96),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2926 49),(R Z6055 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4080 u96 96),Z6944,(R u15 Z621 15)⟩,⟨Z1452,(R Z4957 u102 102),Z1452,Z1452⟩,⟨Z2360,(R (R Z5472 u36 36) u100 100),Z2360,Z2360⟩,⟨(R (R Z3118 u108 108) u128 128),Z6168,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4430 u36 36) u100 100),Z7121,(R u79 Z754 79)⟩,⟨Z1871,(R (R Z5079 u86 86) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2537 113),(R (R Z5721 u96 96) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R Z6304 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z6346,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4516 u36 36) u96 96) u100 100),Z7185,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1928,(R (R Z5139 u96 96) u102 102),Z1928,Z1928⟩,⟨(R Z2593 u98 98),(R (R (R Z5753 u36 36) u100 100) u102 102),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z238 65),Z3663,Z6530,(R u65 Z238 65)⟩,⟨(R u24 Z1080 24),Z4714,Z7440,(R u24 Z1080 24)⟩,⟨(R Z2105 u33 33),(R (R Z5272 u36 36) u100 100),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2778,Z5835,Z2778,Z2778⟩⟩,⟨⟨Z459,Z3845,Z6696,Z459⟩,⟨(R u90 Z1319 90),(R (R Z4863 u36 36) u100 100),Z7799,(R u90 Z1319 90)⟩,⟨(R u44 Z2249 44),(R Z5391 u86 86),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z2988 u26 26),Z6094,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z691,Z4142,Z7001,Z691⟩,⟨Z1504,(R (R (R Z5012 u36 36) u100 100) u102 102),Z1504,Z1504⟩,⟨Z2393,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2393,Z2393⟩,⟨Z3177,Z6210,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3465,Z6438,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z913 u86 86),(R (R Z4564 u36 36) u100 100),(R Z7230 u92 92),(R Z913 u86 86)⟩,⟨Z1977,(R Z5159 u102 102),Z1977,Z1977⟩,⟨Z2652,(R (R Z5770 u36 36) u100 100),Z2652,Z2652⟩⟩,⟨⟨(R Z295 u102 102),Z3699,Z6600,(R Z295 u102 102)⟩,⟨Z1096,Z4760,Z7611,Z1096⟩,⟨Z2135,(R (R (R Z5317 u36 36) u86 86) u100 100),Z2135,Z2135⟩,⟨(R u127 Z2841 127),Z5869,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z500,Z3883,(R Z6889 u92 92),Z500⟩,⟨Z1341,(R Z4910 u96 96),Z1341,Z1341⟩,⟨Z2317,(R Z5413 u86 86),Z2317,Z2317⟩,⟨Z3008,(R Z6122 u92 92),Z3008,Z3008⟩⟩,⟨⟨Z714,Z4242,Z7035,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5032,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z5637,Z2454,Z2454⟩,⟨Z3211,Z6236,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3551,(R Z6467 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R Z4596 u102 102),Z7264,Z970⟩,⟨Z2025,(R Z5195 u86 86),Z2025,Z2025⟩,⟨Z2695,(R (R Z5786 u36 36) u100 100),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3742,Z6627,(R u79 Z340 79)⟩,⟨(R u24 Z1185 24),(R Z4794 u86 86),(R Z7660 u92 92),(R u24 Z1185 24)⟩,⟨(R u44 Z2152 44),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2888,Z6035,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z556 79),Z4028,Z6915,(R u79 Z556 79)⟩,⟨Z1399,(R (R Z4941 u86 86) u96 96),Z1399,Z1399⟩,⟨Z2348,(R Z5456 u96 96),Z2348,Z2348⟩,⟨(R u127 Z3062 127),Z6148,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4301 u86 86),Z7101,(R u79 Z742 79)⟩,⟨Z1783,Z5052,Z1783,Z1783⟩,⟨(R u113 Z2525 113),Z5704,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z6279,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3618,Z6499,(R (R u68 Z191 68) u100 100)⟩,⟨Z1023,Z4652,(R Z7340 u92 92),Z1023⟩,⟨(R Z2053 u36 36),(R Z5236 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2738 113),(R Z5807 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z406,Z3774,Z6660,Z406⟩,⟨(R u24 Z1201 24),(R Z4838 u96 96),(R Z7687 u92 92),(R u24 Z1201 24)⟩,⟨(R u44 Z2192 44),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2943 113),Z6060,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4088 u102 102),Z6970,(R u79 Z646 79)⟩,⟨Z1470,(R (R Z4981 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2364,Z5486,Z2364,Z2364⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6176,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z760 15),Z4456,Z7126,(R u15 Z760 15)⟩,⟨Z1885,(R Z5087 u86 86),Z1885,Z1885⟩,⟨(R u49 Z2542 49),(R Z5726 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z6318,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z6326,(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z4478 u102 102),Z7151,(R u15 Z765 15)⟩,⟨(R Z1897 u33 33),Z5097,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z5737 u96 96),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,Z6507,(R u1 Z200 1)⟩,⟨Z1064,Z4678,Z7380,Z1064⟩,⟨Z2076,(R (R (R Z5258 u36 36) u96 96) u100 100),Z2076,Z2076⟩,⟨Z2750,(R Z5812 u102 102),Z2750,Z2750⟩⟩,⟨⟨Z429,Z3799,Z6667,Z429⟩,⟨(R u24 Z1207 24),(R Z4852 u96 96),Z7706,(R u24 Z1207 24)⟩,⟨Z2231,(R (R (R Z5378 u36 36) u86 86) u100 100),Z2231,Z2231⟩,⟨(R u113 Z2955 113),Z6072,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4100,(R Z6978 u92 92),(R u79 Z658 79)⟩,⟨Z1482,Z4989,Z1482,Z1482⟩,⟨Z2369,Z5495,Z2369,Z2369⟩,⟨(R u63 Z3140 63),Z6190,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6408,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4538 u96 96),Z7195,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1933,Z1933⟩,⟨(R u49 Z2610 49),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z262,Z3680,Z6578,Z262⟩,⟨Z1085,Z4732,Z7470,Z1085⟩,⟨Z2112,(R Z5282 u102 102),Z2112,Z2112⟩,⟨(R (R Z2802 u86 86) u102 102),Z5845,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3861,Z6702,(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),(R Z4868 u102 102),Z7817,(R u90 Z1324 90)⟩,⟨(R u44 Z2261 44),(R Z5396 u86 86),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z2994,Z6100,Z2994,Z2994⟩⟩,⟨⟨Z697,Z4158,Z7012,Z697⟩,⟨Z1515,(R (R Z5018 u36 36) u100 100),Z1515,Z1515⟩,⟨(R Z2399 u102 102),(R Z5606 u96 96),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3195,Z6220,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z6447,(R u65 Z67 65)⟩,⟨Z940,(R (R Z4574 u36 36) u100 100),(R Z7237 u92 92),Z940⟩,⟨Z1998,Z5166,Z1998,Z1998⟩,⟨(R Z2671 u36 36),(R (R Z5775 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z300,Z3725,Z6607,Z300⟩,⟨Z1167,(R (R Z4774 u36 36) u100 100),Z7631,Z1167⟩,⟨(R u44 Z2140 44),(R Z5324 u86 86),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z2852 127),Z5890,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3978,Z6900,Z512⟩,⟨Z1364,Z4920,Z1364,Z1364⟩,⟨Z2327,(R Z5432 u96 96),Z2327,Z2327⟩,⟨Z3018,Z6128,Z3018,Z3018⟩⟩,⟨⟨Z719,(R (R (R Z4274 u36 36) u86 86) u100 100),Z7044,Z719⟩,⟨(R u24 Z1617 24),Z5037,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R (R Z5653 u36 36) u96 96) u100 100),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3223,Z6250,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z6480 u92 92),(R u65 Z130 65)⟩,⟨(R u24 Z977 24),(R Z4612 u102 102),Z7275,(R u24 Z977 24)⟩,⟨Z2032,(R Z5201 u86 86),Z2032,Z2032⟩,⟨Z2700,(R Z5793 u102 102),Z2700,Z2700⟩⟩,⟨⟨Z349,Z3759,Z6639,Z349⟩,⟨(R u24 Z1190 24),Z4800,(R Z7667 u92 92),(R u24 Z1190 24)⟩,⟨Z2168,(R Z5360 u86 86),Z2168,Z2168⟩,⟨(R (R Z2909 u88 88) u128 128),Z6042,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z577,Z4052,Z6930,Z577⟩,⟨Z1404,(R Z4948 u86 86),Z1404,Z1404⟩,⟨Z2353,(R Z5462 u96 96),Z2353,Z2353⟩,⟨Z3084,Z6159,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4330 u36 36) u100 100),(R Z7111 u92 92),(R u79 Z747 79)⟩,⟨(R Z1791 u33 33),(R Z5062 u96 96),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2530 113),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6288,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z6336,(R u1 Z12 1)⟩,⟨(R u79 Z785 79),Z4496,Z7162,(R u79 Z785 79)⟩,⟨(R Z1918 u102 102),(R Z5118 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5744 u96 96),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z6519,(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),Z4688,Z7422,(R Z1071 u86 86)⟩,⟨(R Z2080 u102 102),(R Z5264 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2767,(R Z5816 u102 102),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z441 65),Z3816,Z6671,(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),(R Z4856 u96 96),Z7721,(R u90 Z1262 90)⟩,⟨(R Z2238 u108 108),(R (R Z5383 u86 86) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2965,Z6080,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4112,Z6983,Z671⟩,⟨Z1495,Z5000,Z1495,Z1495⟩,⟨Z2378,Z5505,Z2378,Z2378⟩,⟨(R u127 Z3154 127),Z6199,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z6419,(R u65 Z34 65)⟩,⟨(R Z886 u26 26),(R Z4546 u96 96),(R Z7215 u92 92),(R Z886 u26 26)⟩,⟨(R u34 Z1937 34),(R (R Z5152 u36 36) u100 100),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2624 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z269,Z3688,Z6588,Z269⟩,⟨(R u24 Z1089 24),(R Z4740 u96 96),(R Z7569 u92 92),(R u24 Z1089 24)⟩,⟨Z2122,Z5307,Z2122,Z2122⟩,⟨Z2806,Z5853,Z2806,Z2806⟩⟩,⟨⟨Z489,Z3874,Z6707,Z489⟩,⟨(R u90 Z1334 90),Z4886,Z7851,(R u90 Z1334 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5400 u86 86),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u90 Z3001 90),Z6106,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z706,Z4176,Z7020,Z706⟩,⟨(R u90 Z1533 90),(R Z5023 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5612 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6226,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R Z6458 u92 92),(R u1 Z101 1)⟩,⟨Z950,(R (R Z4582 u36 36) u100 100),Z7242,Z950⟩,⟨Z2007,Z5179,Z2007,Z2007⟩,⟨Z2680,(R (R Z5779 u36 36) u100 100),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z315 15),Z3732,Z6616,(R u15 Z315 15)⟩,⟨(R Z1176 u88 88),(R Z4784 u86 86),(R Z7637 u92 92),(R Z1176 u88 88)⟩,⟨(R u34 Z2145 34),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2870,Z5942,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z539 79),Z4002,(R Z6905 u92 92),(R u79 Z539 79)⟩,⟨Z1382,(R (R Z4927 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2338,Z5440,Z2338,Z2338⟩,⟨(R u127 Z3045 127),Z6138,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z723,(R Z4282 u86 86),Z7052,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5041,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),(R Z5661 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3227 u128 128),Z6266,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3589,(R Z6486 u92 92),(R u68 Z178 68)⟩,⟨Z985,Z4622,Z7290,Z985⟩,⟨Z2039,(R Z5207 u86 86),Z2039,Z2039⟩,⟨(R u49 Z2717 49),(R Z5798 u102 102),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3763,Z6644,(R u68 Z380 68)⟩,⟨(R u24 Z1194 24),Z4809,(R Z7672 u92 92),(R u24 Z1194 24)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R (R Z5364 u86 86) u96 96) u102 102),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u49 Z2917 49),Z6051,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u68 Z602 68),Z4072,Z6939,(R u68 Z602 68)⟩,⟨Z1414,Z4953,Z1414,Z1414⟩,⟨Z2357,(R (R Z5469 u36 36) u100 100),Z2357,Z2357⟩,⟨(R u44 Z3088 44),Z6164,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z751 79),Z4356,(R Z7117 u92 92),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z5076 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2534 113),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6298,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z6342,(R u65 Z21 65)⟩,⟨(R u79 Z791 79),Z4508,Z7172,(R u79 Z791 79)⟩,⟨Z1923,Z5136,Z1923,Z1923⟩,⟨(R u113 Z2572 113),(R Z5750 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z6526,(R u65 Z232 65)⟩,⟨(R u24 Z1077 24),Z4708,Z7435,(R u24 Z1077 24)⟩,⟨Z2095,(R (R (R Z5268 u36 36) u100 100) u102 102),Z2095,Z2095⟩,⟨Z2774,Z5826,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z450 65),Z3830,Z6692,(R u65 Z450 65)⟩,⟨(R u90 Z1268 90),(R (R Z4860 u36 36) u100 100),Z7731,(R u90 Z1268 90)⟩,⟨(R u44 Z2245 44),(R (R Z5388 u86 86) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2977,Z6090,Z2977,Z2977⟩⟩,⟨⟨Z688,(R Z4126 u86 86),Z6989,Z688⟩,⟨Z1500,(R Z5009 u96 96),Z1500,Z1500⟩,⟨Z2386,(R Z5589 u102 102),Z2386,Z2386⟩,⟨(R u127 Z3165 127),Z6204,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3462,Z6428,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u90 Z904 90),(R (R (R Z4556 u36 36) u100 100) u102 102),Z7226,(R u90 Z904 90)⟩,⟨(R u34 Z1943 34),(R (R Z5156 u36 36) u100 100),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2635 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3694,Z6595,Z275⟩,⟨Z1093,(R Z4752 u86 86),Z7582,Z1093⟩,⟨Z2131,(R Z5314 u86 86),Z2131,Z2131⟩,⟨(R u127 Z2834 127),Z5863,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3880,Z6712,(R u90 Z497 90)⟩,⟨(R (R u90 Z1338 90) u92 92),Z4901,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2300,(R Z5408 u86 86),Z2300,Z2300⟩,⟨Z3005,Z6112,Z3005,Z3005⟩⟩,⟨⟨Z710,Z4202,Z7032,Z710⟩,⟨Z1553,(R Z5027 u102 102),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5622 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z6231,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3536,(R Z6463 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,(R Z4592 u102 102),Z7247,Z966⟩,⟨Z2016,Z5188,Z2016,Z2016⟩,⟨Z2688,(R (R Z5783 u36 36) u100 100),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z331 79),Z3738,Z6622,(R u79 Z331 79)⟩,⟨Z1181,(R (R Z4790 u86 86) u102 102),(R Z7642 u92 92),Z1181⟩,⟨(R u44 Z2149 44),(R Z5350 u86 86),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u24 Z2878 24),Z6031,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4012 u36 36) u100 100),Z6910,(R u79 Z550 79)⟩,⟨(R Z1390 u92 92),Z4935,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,Z5453,Z2344,Z2344⟩,⟨(R u127 Z3056 127),Z6144,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4294 u86 86),Z7078,(R u15 Z732 15)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z5049,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u49 Z2518 49),Z5694,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z6271,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3614,(R Z6491 u92 92),(R u68 Z188 68)⟩,⟨(R u68 Z1006 68),Z4644,Z7331,(R u68 Z1006 68)⟩,⟨Z2050,Z5214,Z2050,Z2050⟩,⟨(R u113 Z2731 113),(R Z5803 u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z394,Z3769,Z6652,Z394⟩,⟨(R u24 Z1198 24),Z4831,(R Z7684 u92 92),(R u24 Z1198 24)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5370 u86 86) u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u49 Z2930 49),(R Z6056 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4082 u36 36) u100 100),Z6945,(R u15 Z622 15)⟩,⟨Z1456,Z4963,Z1456,Z1456⟩,⟨Z2361,(R Z5477 u102 102),Z2361,Z2361⟩,⟨(R (R Z3119 u92 92) u128 128),Z6170,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4432 u36 36) u100 100),Z7122,(R u79 Z755 79)⟩,⟨Z1873,(R Z5084 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2538 113),(R (R Z5722 u96 96) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z6306,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z6347,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4518 u96 96) u102 102),Z7186,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1929 34),(R Z5144 u96 96),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2594,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3665,Z6532,(R u65 Z239 65)⟩,⟨Z1081,Z4716,Z7441,Z1081⟩,⟨(R Z2107 u33 33),(R (R Z5273 u36 36) u100 100),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2781,Z5838,Z2781,Z2781⟩⟩,⟨⟨Z472,Z3847,Z6698,Z472⟩,⟨(R u90 Z1320 90),(R (R Z4864 u36 36) u100 100),Z7801,(R u90 Z1320 90)⟩,⟨(R u44 Z2252 44),(R Z5392 u86 86),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z2989 u26 26),Z6095,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z693,Z4144,Z7003,Z693⟩,⟨Z1508,(R (R Z5013 u36 36) u100 100),Z1508,Z1508⟩,⟨(R Z2395 u102 102),(R (R Z5599 u96 96) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3183,Z6211,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,Z6440,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R Z4565 u36 36) u100 100),(R Z7231 u92 92),Z917⟩,⟨Z1978,(R Z5160 u102 102),Z1978,Z1978⟩,⟨Z2665,(R (R Z5771 u36 36) u100 100),Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3701,Z6602,(R (R Z296 u86 86) u102 102)⟩,⟨Z1129,Z4765,Z7615,Z1129⟩,⟨Z2136,(R (R Z5318 u86 86) u102 102),Z2136,Z2136⟩,⟨(R u127 Z2846 127),Z5870,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3884,Z6890,(R u90 Z501 90)⟩,⟨Z1343,(R Z4912 u102 102),Z1343,Z1343⟩,⟨Z2318,(R Z5414 u86 86),Z2318,Z2318⟩,⟨(R u90 Z3009 90),(R Z6123 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z715,(R Z4262 u86 86),Z7036,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5033,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u44 Z2465 44),Z5639,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3212,Z6242,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R Z6468 u92 92),(R u65 Z126 65)⟩,⟨(R u24 Z971 24),(R Z4597 u102 102),Z7266,(R u24 Z971 24)⟩,⟨Z2027,(R Z5196 u86 86),Z2027,Z2027⟩,⟨(R Z2696 u100 100),(R (R Z5788 u36 36) u100 100),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z6628,(R u79 Z341 79)⟩,⟨(R u24 Z1186 24),(R Z4795 u86 86),(R Z7663 u92 92),(R u24 Z1186 24)⟩,⟨(R u34 Z2153 34),(R (R Z5354 u86 86) u102 102),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2891,Z6036,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z557 79),Z4036,Z6916,(R u79 Z557 79)⟩,⟨Z1400,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1400,Z1400⟩,⟨Z2349,(R Z5457 u96 96),Z2349,Z2349⟩,⟨(R u127 Z3063 127),Z6154,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4302 u86 86),Z7106,(R u79 Z743 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z5053,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2526 113),(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6280,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3619,Z6500,(R (R u68 Z192 68) u100 100)⟩,⟨Z1025,Z4660,(R Z7341 u92 92),Z1025⟩,⟨(R Z2055 u36 36),(R Z5238 u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2739 113),(R Z5808 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,Z6662,(R u1 Z414 1)⟩,⟨(R u24 Z1202 24),(R (R Z4839 u36 36) u100 100),Z7697,(R u24 Z1202 24)⟩,⟨(R u44 Z2193 44),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2946 113),Z6067,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4090,(R Z6971 u92 92),(R u79 Z647 79)⟩,⟨Z1471,Z4984,Z1471,Z1471⟩,⟨Z2365,Z5490,Z2365,Z2365⟩,⟨Z3124,Z6182,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z761 15),Z4464,Z7127,(R u15 Z761 15)⟩,⟨(R Z1892 u33 33),Z5090,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2543 49),(R Z5728 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z6319,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38831 ok38831)
