import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960826814480) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 123158188228672) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434573) (lf 1098981670956818492) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641205941) (lf 945846087204864036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 85770229153820) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 123159664312404) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549304248486510676) (lf 1099005867393450088) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1007711) (lf 127550328799288) (lf 1007711) (lf 1007711))) (node (node (lf 99516339626131) (lf 1117024657037197352) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026805) (lf 1004413776973873164) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 127550328799240) (lf 843877) (lf 843877)) (lf 3162411)) (node (node (lf 778273) (lf 1008911881727377460) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 860290894061338662) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425608) (lf 9002749779680795328532) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490139))) (node (node (node (lf 1089541) (lf 8043708236831480463376) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 136352864600148) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020455122562727954) (lf 1099000917779185732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 7748515307749944885286) (lf 16577880247) (lf 16577880247))) (node (node (lf 79174300680324) (lf 1116988373152940072) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996995733) (lf 122605479125012) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398278219) (lf 882786895388639240) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 1044938474622943292) (lf 1958079) (lf 1958079))) (node (node (lf 10738647188) (lf 864793387331960876) (lf 10738647188) (lf 10738647188)) (node (lf 68723570810925) (lf 1004400583371014164) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925315) (lf 738667310071709708) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 1564823) (lf 9150512901047276126260) (lf 1564823) (lf 1564823)) (node (lf 128106595147973) (lf 1044940128051331110) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 945837291111645204) (lf 16846250155) (lf 16846250155)) (lf 3195253))) (node (node (node (lf 13221798021) (lf 810733698323677212) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 117653516222540) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 972888576562495562) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283625) (lf 97861904039986) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187857) (lf 109963645501480) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 14965735432) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 990882084149297160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 990907372917112912) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 113254932774956) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 990873288258060308) (lf 1564859) (lf 1564859)) (node (lf 1876133) (lf 909804095509299212) (lf 1876133) (lf 1876133)) (lf 3227975)) (node (node (lf 15101075617) (lf 7896134305132256542774) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 1004411580500721714) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 9002956945263654748180) (lf 16040714415) (lf 16040714415)) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 9150422815860589019164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 1117005965339295822) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 1004421478253002834) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 990895278289027128) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 13422788648) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 666609717040283660) (lf 1531963) (lf 1531963)) (node (lf 14832844956) (lf 111055640920072) (lf 14832844956) (lf 14832844956)) (lf 3293461)) (node (node (lf 103914386186381) (lf 9150395804158429397038) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 909817291058266148) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 8560181039900245147660) (lf 16577781927) (lf 16577781927)) (lf 3342673)) (node (node (lf 125356406513826) (lf 1008923976758116410) (lf 125356406513826) (lf 125356406513826)) (node (lf 51132727140365) (lf 6375997496) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 882795691481956388) (lf 16443662547) (lf 16443662547)) (lf 15033720956)))) (node (node (node (node (lf 90119) (lf 900818891184701456) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 119860189937740) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884099148) (lf 1004413780731969604) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1117027414004498612) (lf 8560262117887677497380) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42333143932939) (lf 98959536521256) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412501) (lf 136354475212884) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509769) (lf 76969572139016) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105591) (lf 1044953867785797688) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 837768490630152236) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064504365) (lf 1004418175020449804) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 1098997064119549960) (lf 942183) (lf 942183)) (lf 3506477)) (node (node (lf 778255) (lf 927851486481334324) (lf 778255) (lf 778255)) (node (lf 118211393167559) (lf 1004410480183771174) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960523) (lf 9002758786880050085908) (lf 7449960523) (lf 7449960523)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 1008923973939544080) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 117661166960726) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970954113218) (lf 945864779774967878) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 9002812842170206535722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 109963242799144) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 107764958093380) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 945837291111350280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801))) (node (node (lf 14496825494) (lf 102262903357484) (lf 14496825494) (lf 14496825494)) (node (lf 106115557187741) (lf 882786897200971796) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 747674507715854348) (lf 7852597349) (lf 7852597349)) (lf 3473729)) (node (node (lf 8191210140627507527822) (lf 1008926175378751540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 105014769418282) (lf 118760746303684) (lf 118760746303684)) (node (lf 16108044516) (lf 1098959680723943444) (lf 16108044516) (lf 16108044516)) (lf 3424633))) (node (node (node (lf 1543577607) (lf 109961632120860) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 8322187340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672078421) (lf 1044957722653294666) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302812360920) (lf 9002893911361545863218) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10035172900632860393480) (lf 102262903357480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 108858027065352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605901) (lf 91263223513096) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 9003002015344788996178) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 15033008172) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705601592) (lf 1098983322371915796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1098955282677432332) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 417827) (lf 900825491073138746) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1004418177570586674) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 6272640672762163413028) (lf 16175194345) (lf 16175194345)) (lf 123156242235408))) (node (node (node (lf 1138699) (lf 1008911880116764700) (lf 1138699) (lf 1138699)) (node (lf 133602945179827) (lf 9150548944137946316878) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415303) (lf 1044957723190165586) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 107757508788280) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 15033008168) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 860278797688422412) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 127550328602632) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 121506840682645) (lf 123156979941422) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565911115702338) (lf 1004418176631062564) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 108807751488355205487820840) (lf 8560199054298754662412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277139)) (node (node (lf 1368103) (lf 1117002671636545600) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 118753631862840) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1044925280483213348) (lf 16846315731) (lf 16846315731)) (lf 702640712344371216)))) (node (node (node (node (lf 1138821) (lf 864770301614358544) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 113263120121934) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513271052884082704) (lf 1004418178778546244) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8121147479) (lf 9002812839971183280166) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 13422133288) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 981902374833176662) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 990868890009567240) (lf 14564384969) (lf 14564384969)) (node (lf 2056439) (lf 7453367414664683094076) (lf 2056439) (lf 2056439))) (node (node (lf 1237127) (lf 123157382332460) (lf 1237127) (lf 1237127)) (node (lf 68723570860061) (lf 1044957718492545036) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 8559955859918876213260) (lf 1925349) (lf 1925349)) (lf 3522863)) (node (node (lf 1319055) (lf 1117002670831239220) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 105014501179430) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 801722102901522452) (lf 7181262891) (lf 7181262891)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 1117015862554853392) (lf 2483200005) (lf 2483200005)) (node (lf 1351112876580175884) (lf 131956429357168) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8929206034056095482002) (lf 990900776048754758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 1044928579018096682) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956871) (lf 1116991671687872552) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 122604941836296) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139083) (lf 747687700647411720) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018081) (lf 8117513256112264724548) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107144219) (lf 1116998268757737516) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365684) (lf 909808494965243924) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852564517) (lf 6567806579146423091212) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 1319069) (lf 123157382922292) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 909820589593149482) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 9002893894868871446548) (lf 7449927727) (lf 7449927727)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 85770228826140) (lf 4765048839) (lf 4765048839)) (node (lf 16174817425) (lf 117656066375756) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610133) (lf 122609640030288) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315186392) (lf 9002956961756329164850) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 87970662170764) (lf 1116998268757737512) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136309) (lf 115455096930312) (lf 66524279136309) (lf 66524279136309)) (node (lf 51132995575837) (lf 1098969576328445960) (lf 51132995575837) (lf 51132995575837)) (lf 3326217)) (node (node (lf 51131384569869) (lf 136347495596076) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559201) (lf 1004393987374891044) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 846753701128798220) (lf 6912794663) (lf 6912794663)) (lf 3342667)) (node (node (lf 1466531) (lf 864793391358541882) (lf 1466531) (lf 1466531)) (node (lf 44535388921925) (lf 1098983324385181746) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974505) (lf 765702100364902436) (lf 1974505) (lf 1974505)) (lf 123159128072270))) (node (node (node (lf 9597722763) (lf 109961632776220) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 981897976786665550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1044953867785855064) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619388) (lf 1098986069003108408) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46732801187861) (lf 113258019799080) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393259) (lf 860290892316508172) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 945863679390810120) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 121506572181645) (lf 6863008549512073887796) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 1044940127917113380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028456) (lf 1098955282677628940) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490135)) (node (node (lf 100617059360903) (lf 1116998268757835840) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 134148203995192) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 8560136017098110894116) (lf 2007157) (lf 2007157)) (lf 783705503087001616)))) (node (node (node (node (lf 1204359) (lf 123158725263376) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1117005970708299854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 1004423676336767044) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 972868784883171366) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720907) (lf 136347495268392) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299813) (lf 9150666042126304673878) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711950553) (lf 765693303332175880) (lf 16711950553) (lf 16711950553)) (node (lf 2023663) (lf 9002893916859104002108) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 109963377033260) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 1004392886789505044) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 6936714439023520940044) (lf 1925351) (lf 1925351)) (lf 3309875)) (node (node (lf 1269903) (lf 123157382529076) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 972868785353195558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925291) (lf 882786895388934164) (lf 1925291) (lf 1925291)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 85767007567900) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 113255335444556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 111057050402890) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950812216) (lf 1044928579018293290) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 100060658843688) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319459988) (lf 90166329114632) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956933029675210) (lf 891802890870751240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 990902974870585418) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550643867) (lf 117661166649388) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 945837291984273428) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 9002812825677532119052) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 1319057) (lf 864791189114060854) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 1004423674591936554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 945837291111841812) (lf 16175194319) (lf 16175194319)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 7084387479601361141788) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660560) (lf 963883575726997582) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135043605) (lf 127550328922192) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 882808885621522488) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 13422460968) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 122610311200776) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839352759550854397980) (lf 1098971775351734280) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3375377)) (node (node (lf 85837127663781805736230924) (lf 15033401388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 882795693293994020) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 7453367388276404027404) (lf 15638257831) (lf 15638257831)) (lf 3211601)) (node (node (lf 88255274378863047984037892) (lf 1008919578711539770) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 122608700391480) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 6936777502612443775012) (lf 7852679219) (lf 7852679219)) (lf 123159664943190))) (node (node (node (lf 11476787339) (lf 7896134290838605381660) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 9150666037728258162766) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 1044957723861254236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025498824769596) (lf 1098987168514752568) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 83418980840616371454885892) (lf 117656066375720) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 1004410478438940684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 945866977925742600) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326245)) (node (node (lf 8117288054694580748428) (lf 9150422829054728552500) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 860285396503117862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803273) (lf 738671706507608084) (lf 136905372803273) (lf 136905372803273)) (lf 3277145)) (node (node (lf 1035927981531652258) (lf 9150512907644345892928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 103360469008444) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 909817290051633188) (lf 68727329169461) (lf 68727329169461)) (lf 79170474672144))))) (node (node (node (node (node (lf 90117) (lf 927820693310373904) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 113263120072780) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523155985) (lf 891820484734795844) (lf 44535523155985) (lf 44535523155985)) (node (lf 136355885498596) (lf 1044925280483409956) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7453250302387237781643) (lf 1008923974744850460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 1080981565829988436) (lf 64325524299827) (lf 64325524299827)) (node (lf 189121973370964) (lf 666609712007053320) (lf 189121973370964) (lf 189121973370964)) (node (lf 909407) (lf 134148203872312) (lf 909407) (lf 909407))) (node (node (lf 10537312389) (lf 136347764326440) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026797) (lf 76972189941772) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 134148203872264) (lf 876645) (lf 876645)) (lf 3375405)) (node (node (lf 221199) (lf 9150449850652492824628) (lf 221199) (lf 221199)) (node (lf 12027664488512300269574) (lf 1004406082137194534) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465800) (lf 747678905762365460) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195229))) (node (node (node (lf 872488965) (lf 1008919575892967440) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 13422788692) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 909835982755938374) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 9002893904764476096550) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771571798154) (lf 95665833492520) (lf 85771571798154) (lf 85771571798154)) (node (lf 134702859460787) (lf 105015306608690) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626206978123) (lf 891794094777597960) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 1098981670956695612) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118757994446996) (lf 109963645501484) (lf 118757994446996) (lf 118757994446996)) (node (lf 68723570810909) (lf 122605479067668) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 8560027917512914272268) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 1826967) (lf 1116991671688134708) (lf 1826967) (lf 1826967)) (node (lf 128107668906183) (lf 1098983323579875366) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 972858889278521364) (lf 15772246187) (lf 15772246187)) (lf 3277173))) (node (node (node (lf 882795696851353733) (lf 819740897712635932) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040452263) (lf 119852807913548) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 990902975072010314) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283609) (lf 1044932977064607794) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9346855575561) (lf 102260219002920) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 103360468844552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1044925280483049480) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 1098993765584617552) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 5637767212) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 1004423673115541524) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 76971183112204) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 303139) (lf 123157516812342) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 909824987639660594) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 8560280123490093989908) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 1188972292462395396) (lf 837755300919853084) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 92487031301390908245950482) (lf 113258019848270) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 990907373118521426) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 1044938474622779448) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 113254932774952) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1004384090159480844) (lf 33539064487979) (lf 33539064487979)) (node (lf 15034196124) (lf 5369167880) (lf 15034196124) (lf 15034196124)) (lf 3326229)) (node (node (lf 121506572230797) (lf 9150449847353957941294) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 1004413778584485924) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 9002902897670079692812) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 125355399856260) (lf 123157785575482) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 14965932088) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 909817289648832548) (lf 16443662515) (lf 16443662515)) (lf 702640709391581200)))) (node (node (node (node (lf 155655) (lf 810727102864588816) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 15034024012) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513254010252525584) (lf 107758515519556) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 134706416615604) (lf 9003056033251550101540) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 24740957921293) (lf 100059182366760) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286629) (lf 15033401428) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930391) (lf 882782497342062600) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 1044956066809086008) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 864790088797028396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860085) (lf 972854491702034444) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 1099005860212703240) (lf 942187) (lf 942187)) (lf 3359023)) (node (node (lf 86441664369572614215221262) (lf 109963243061300) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1004411579695415334) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960491) (lf 765693304271880212) (lf 7449960491) (lf 7449960491)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 9150548910053085855760) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 123159933681754) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380672499858) (lf 1004418178912763974) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 846770192461004842) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 98961147199528) (lf 5301739535) (lf 5301739535)) (node (lf 103915996881045) (lf 122609640030271) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357895706) (lf 972858889278226440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 8560199085085080240196) (lf 8658034753) (lf 8658034753))) (node (node (lf 14496825492) (lf 109964048203820) (lf 14496825492) (lf 14496825492)) (node (lf 103916399665309) (lf 1004410478975811604) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 6936723446222775697420) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 2214830097) (lf 9150566944242804670516) (lf 2214830097) (lf 2214830097)) (node (lf 127556839325892) (lf 860290894329774122) (lf 127556839325892) (lf 127556839325892)) (node (lf 1966314) (lf 9002857866071852417044) (lf 1966314) (lf 1966314)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 85767544471580) (lf 2617319431) (lf 2617319431)) (node (lf 12953444497) (lf 981902372551442508) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076821) (lf 1098989367538212938) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284712) (lf 9002902918560800620594) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10035389081661512728588) (lf 109964048203816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1107989974220062870) (lf 122608834625544) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398229021) (lf 846767993437601800) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 9003056064037875679324) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521677) (lf 123159127375916) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268288241696) (lf 1098959680724262932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 7231970430594467725324) (lf 7986815079) (lf 7986815079)) (lf 3195211)) (node (node (lf 1351843) (lf 864793388674187322) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 1004423675128807474) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974511) (lf 747687701855387684) (lf 1974511) (lf 1974511)) (lf 10939105320))) (node (node (node (lf 2885787659) (lf 9150449837458353291292) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 963883578277150798) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 1098993765584724050) (lf 119311441649815) (lf 119311441649815)) (node (lf 1130536563082215610) (lf 945863679390810168) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14161436819) (lf 136347495530536) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 1004393985764278284) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 134148203675656) (lf 778319) (lf 778319)) (lf 3408159)) (node (node (lf 103914654638221) (lf 1008923975952810030) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953868503918561476612) (lf 972867685841567780) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282160193960349040680) (lf 9002920912068589207564) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293523)) (node (node (lf 30239724216359) (lf 109964048695360) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 120952655151160) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 1098968476816965668) (lf 16846315699) (lf 16846315699)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1204357) (lf 109960827076624) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 963883583377424462) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 972885278027612228) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 846767993437749286) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 5100634152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864357) (lf 1080987070233444438) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711885015) (lf 1044912086343319560) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 882808886426894396) (lf 2056431) (lf 2056431))) (node (node (lf 1499287) (lf 1116991671687872556) (lf 1499287) (lf 1499287)) (node (lf 35738221977645) (lf 1098955282677751820) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 9002677717688710758412) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 1564833) (lf 109963243388980) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 91265841102886) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958123) (lf 7748434233061047418900) (lf 1958123) (lf 1958123)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 85764860084252) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 136354475868280) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 1004423676470984774) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 1098971775351849002) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745239183) (lf 98964368425000) (lf 11745239183) (lf 11745239183)) (node (lf 846776247694688404) (lf 81368088477704) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510733373595) (lf 765702099425329160) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 9002956971651933814852) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107389979) (lf 105561438289964) (lf 6107389979) (lf 6107389979)) (node (lf 105565801365660) (lf 1004413777510744084) (lf 105565801365660) (lf 105565801365660)) (node (lf 6778560549) (lf 765688907835981836) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 10805813393) (lf 9150666023434607001652) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 93464864358442) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 9002902902068126203924) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 7084360458003596869660) (lf 11208351879) (lf 11208351879)) (node (lf 12886327440) (lf 123159932780620) (lf 12886327440) (lf 12886327440)) (node (lf 64327672045637) (lf 118753631862864) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410180968664) (lf 9002983983354093436978) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1204243) (lf 105561438289960) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 122609640030216) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556701) (lf 909820588183601160) (lf 68725718556701) (lf 68725718556701)) (lf 3244301)) (node (node (lf 85837127663781805736280084) (lf 8322187308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559293) (lf 1004400584444756004) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 8117414146134136815628) (lf 16040927463) (lf 16040927463)) (lf 3490125)) (node (node (lf 1351717) (lf 109963645648954) (lf 1351717) (lf 1351717)) (node (lf 51132727140427) (lf 1098976173398679602) (lf 51132727140427) (lf 51132727140427)) (node (lf 2105585) (lf 765702101975515172) (lf 2105585) (lf 2105585)) (lf 123159128334414))) (node (node (node (lf 10403029131) (lf 85767544733724) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 1080987069696573518) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571270) (lf 1098997064119607384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 108857020432440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836931262867980292) (lf 15033073704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393243) (lf 846753702135431180) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 1098986069003108360) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 121508719730837) (lf 7084369478396991160372) (lf 121508719730837) (lf 121508719730837)) (node (lf 125357748953282) (lf 1098968476817285156) (lf 125357748953282) (lf 125357748953282)) (node (lf 136905372803303) (lf 8560235083095773691916) (lf 136905372803303) (lf 136905372803303)) (lf 3178841)) (node (node (lf 127005875364007) (lf 927847081992372288) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 882808887433527356) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 9002857874867945439268) (lf 68727597867093) (lf 68727597867093)) (lf 837748699420753936)))) (node (node (node (node (lf 1204363) (lf 79170474967056) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 117661166649428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 1044942872669577284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 1044926379994841126) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720901) (lf 8321859624) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299797) (lf 1080981566635507798) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885001) (lf 801722100888010760) (lf 16711885001) (lf 16711885001)) (node (lf 2023647) (lf 909830484191166524) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 100061195714604) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 860278798225293332) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 7231862344203410636812) (lf 1990887) (lf 1990887)) (lf 3326259)) (node (node (lf 1564827) (lf 1116991671688069172) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 1004421475300212774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 891794094777892884) (lf 16040943819) (lf 16040943819)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 123155771621404) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 123159127375948) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 122609103142986) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554793) (lf 1098971775352045610) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 123157516566568) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 122606552645640) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 909817289648668680) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 1044946171204337738) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 119860189937708) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1004418175557320724) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 846753699786588172) (lf 15638241445) (lf 15638241445)) (lf 3342661)) (node (node (lf 1581217) (lf 9150449851752004452406) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 1098971775352168490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 990873288056635412) (lf 16175194287) (lf 16175194287)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 900822190524940316) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660560) (lf 981897974504915022) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 134148203995216) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 891816085010481208) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 119860189937704) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 127550328922120) (lf 66524816023605) (lf 66524816023605)) (node (lf 105181121517887267174711324) (lf 1098976173398310920) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3490065)) (node (node (lf 86322065875085) (lf 136347764326444) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1004410480049553444) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 882782498147827724) (lf 16040911047) (lf 16040911047)) (lf 3244369)) (node (node (lf 88255274414891845003001860) (lf 963872580610719802) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 108858027065400) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 801730898994544676) (lf 7718199347) (lf 7718199347)) (lf 123159665205334))) (node (node (node (lf 13624270987) (lf 1008919576698273820) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 1080977168588996686) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 1098999263142862940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 111056043720760) (lf 1056891) (lf 1056891))) (node (node (lf 10182981059645553156100) (lf 123159932780584) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9224227824150619963546) (lf 891789698409218060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764448) (lf 1044946171204288520) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 837768495059386420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 1004400584578973734) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063176) (lf 6936714443421567451156) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293529)) (node (node (lf 1035923583015338118) (lf 927847084676726848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 1004418178241675324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434528969722038816768052) (lf 7748542328248197529636) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 123154966315024))))) (node (node (node (node (node (lf 155653) (lf 79170474704912) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 13422461004) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117027414004498612) (lf 1098968476817162276) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 1117015863360159772) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 123159932780628) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248486510676) (lf 738667307118723080) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 115457138689183988937637950) (lf 1044950569250865208) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147990677) (lf 123156979630124) (lf 12147990677) (lf 12147990677)) (node (lf 35738222026781) (lf 122604942393356) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1098993765584617480) (lf 942181) (lf 942181)) (lf 3391789)) (node (node (lf 778267) (lf 864790092823658548) (lf 778267) (lf 778267)) (node (lf 12027736546106338197510) (lf 882810541465698342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621449416) (lf 7231871355800711905300) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244381))) (node (node (node (lf 1409359877) (lf 963849490866536464) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 123159665246294) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 1004413780866187334) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 9002956955159259398182) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771370446980) (lf 819754091852234792) (lf 85771370446980) (lf 85771370446980)) (node (lf 99517816152213) (lf 12818571320) (lf 99517816152213) (lf 99517816152213)) (node (lf 67626072694859) (lf 909808493555515400) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 9003002003250161090620) (lf 8658067577) (lf 8658067577))) (node (node (lf 118757994446996) (lf 123157785034796) (lf 118757994446996) (lf 118757994446996)) (node (lf 68723570745373) (lf 846758100181942292) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 9002749775282748817420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 1564815) (lf 1008923976355463220) (lf 1564815) (lf 1564815)) (node (lf 128107668906181) (lf 1098969576328912934) (lf 128107668906181) (lf 128107668906181)) (node (lf 16108044516) (lf 990873288056438804) (lf 16108044516) (lf 16108044516)) (lf 3309941))) (node (node (node (lf 1105927) (lf 837755296490553372) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 15033073740) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 1004423676739420234) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238745) (lf 1098976173398360114) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18143082815497) (lf 123157785034792) (lf 18143082815497) (lf 18143082815497)) (node (lf 855784546461073558) (lf 107758515421192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605909) (lf 1098968476816801800) (lf 68725718605909) (lf 68725718605909)) (node (lf 3285391) (lf 1098999263142838352) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 117653516156972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 1044916484390510612) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 990868890009927692) (lf 16443547813) (lf 16443547813)) (lf 3293511)) (node (node (lf 319523) (lf 1008923976489680950) (lf 319523) (lf 319523)) (node (lf 129207314768011) (lf 1004413779524010034) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200723048) (lf 9003001981259928535060) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539327))) (node (node (node (lf 1188972292932182022) (lf 900825489059872796) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 92487031319405306755432466) (lf 8043744299713359953998) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1004423677276291154) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1098981670956531768) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 5637767208) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 738667311078342668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 115454224302088) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 121508719730843) (lf 109962840342574) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 90166329475108) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 909804095912099852) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 1026919682161262724) (lf 109964048302144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249052440094493458444) (lf 115455096930360) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577880275) (lf 90165322645540) (lf 16577880275) (lf 16577880275)) (lf 7084252365015470014480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905282241593360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 136352864600140) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716465226540220432) (lf 122608700489796) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136355885383860) (lf 6936741474914936373286) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 42333143965709) (lf 102258474057768) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 1008926177660452950) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272279) (lf 891789696731021320) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 1098999263142838328) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 109963242799148) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 1004423672578670604) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 6051198665889813790732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175)) (node (node (lf 1319067) (lf 981894682009878580) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 909832139229970470) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266891) (lf 9002776801278559600660) (lf 8255266891) (lf 8255266891)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 963849493416689680) (lf 2483134469) (lf 2483134469)) (node (lf 1351112876580225060) (lf 1117012567778066522) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1089988771729391762) (lf 972886377539240006) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 882798990016839722) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301985295) (lf 98961684070440) (lf 5301985295) (lf 5301985295)) (node (lf 134702859460773) (lf 134153237332063) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733439179) (lf 1044916484389896200) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 990899676335702084) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378251) (lf 105558753935404) (lf 1946378251) (lf 1946378251)) (node (lf 106115557138589) (lf 891794096455729172) (lf 106115557138589) (lf 106115557138589)) (node (lf 7047258149) (lf 8117315066942334484492) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 4362346525) (lf 1080987067951743028) (lf 4362346525) (lf 4362346525)) (node (lf 127557845983430) (lf 882798991828877354) (lf 127557845983430) (lf 127557845983430)) (node (lf 1917156) (lf 7748515297854340235284) (lf 1917156) (lf 1917156)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 123155771654172) (lf 4764803079) (lf 4764803079)) (node (lf 16174817455) (lf 123159664312396) (lf 16174817455) (lf 16174817455)) (node (lf 64327403610181) (lf 1099000918181838922) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284696) (lf 9002920932959310135346) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956877) (lf 105558217064488) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 111057050353672) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 972868784883023880) (lf 68725718605853) (lf 68725718605853)) (lf 3227913)) (node (node (lf 33537050976269) (lf 119852807913516) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 1099000914557960212) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 7305757406889440149516) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 1368227) (lf 1008911882130030650) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1044957721042681906) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194345) (lf 6936723459416915230756) (lf 16175194345) (lf 16175194345)) (lf 15034024099))) (node (node (node (lf 5033271307) (lf 864776898684125212) (lf 5033271307) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 1008926177123582030) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 1099000918718709842) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329235005) (lf 990899676335603768) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 8322121768) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 1004400582834143244) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 103359462211592) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 121508719763613) (lf 1008926174976098350) (lf 121508719763613) (lf 121508719763613)) (node (lf 11953940561512599404548) (lf 990882084351082532) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 990868890010124300) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342675)) (node (node (lf 88859811084653856798556166) (lf 105558754033728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 122610311200824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 846766895268331556) (lf 16309182643) (lf 16309182643)) (lf 702640715028725776)))) (node (node (node (node (lf 1335429) (lf 109960827142160) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 981897981886939214) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 1004421477313478724) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 882796790993584166) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 5637505064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864341) (lf 1117015867252473942) (lf 64325255864341) (lf 64325255864341)) (node (lf 136904298930377) (lf 1098955282677071880) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056415) (lf 8117450201319434911804) (lf 2056415) (lf 2056415))) (node (node (lf 1761431) (lf 98964368425004) (lf 1761431) (lf 1761431)) (node (lf 35738221977629) (lf 1099000914021089292) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 6125057699778824273932) (lf 1876163) (lf 1876163)) (lf 3195187)) (node (node (lf 1826977) (lf 927840484519936052) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 945860936248999974) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056427) (lf 9002812830075578630164) (lf 2056427) (lf 2056427)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 864776894657396764) (lf 4630814725) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 15034024060) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972369477) (lf 1098987168514957382) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 7453331375972059414570) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892722831) (lf 864791188308672552) (lf 13892722831) (lf 13892722831)) (node (lf 1098981675319574692) (lf 81370235961352) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 138003407855819) (lf 90163711868936) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 9003002007648207601732) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361555) (lf 13422395436) (lf 10537361555) (lf 10537361555)) (node (lf 103916332548252) (lf 81370236452884) (lf 103916332548252) (lf 103916332548252)) (node (lf 1908965) (lf 8560054939110678544396) (lf 1908965) (lf 1908965)) (lf 3227973)) (node (node (lf 12953329821) (lf 1116991671956865076) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 1004418177033715754) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 8560199058696801173524) (lf 16175194347) (lf 16175194347)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 9150395794262824747036) (lf 13355835527) (lf 13355835527)) (node (lf 16107700398) (lf 15033401420) (lf 16107700398) (lf 16107700398)) (node (lf 51132995510293) (lf 120952655151184) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 9003001997752602951730) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 13422395432) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 118753631862792) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 990885382684229640) (lf 68725718491165) (lf 68725718491165)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 123159664312364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 105014366765092) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 8560136003903971360780) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 29140078370853) (lf 109963645714490) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 105015977410616) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 8560054952304818077732) (lf 1990771) (lf 1990771)) (lf 15033720916))) (node (node (node (lf 11476770955) (lf 963856087936237596) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 1117015866715603022) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 1099000919121363032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227422780) (lf 945864778902454328) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182981059645553156114) (lf 136347495596072) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7010609527555859234970) (lf 1004406080392364044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345474265) (lf 1044943972181000200) (lf 141302345474265) (lf 141302345474265)) (lf 3260709)) (node (node (lf 121508719730829) (lf 7084387492795500675124) (lf 121508719730829) (lf 121508719730829)) (node (lf 109964384813188) (lf 860280998456541222) (lf 109964384813188) (lf 109964384813188)) (node (lf 136905372803301) (lf 8560280119092047478796) (lf 136905372803301) (lf 136905372803301)) (lf 3211609)) (node (node (lf 127005875298439) (lf 7896134310629814681664) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 1004411581171810364) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 7453367401470543560740) (lf 68727597867061) (lf 68727597867061)) (lf 109960826781712)))) (node (node (node (node (lf 1335435) (lf 927820693713305616) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 119860189937748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 1044957722250641476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 1098969576328593446) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 109962840096808) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 1080987070501879898) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867454570696) (lf 81367618715656) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023615) (lf 8117477222917199183932) (lf 2023615) (lf 2023615))) (node (node (lf 14563860629) (lf 123157516566572) (lf 14563860629) (lf 14563860629)) (node (lf 68723839311901) (lf 1004393986301149204) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 7305649320498383061004) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 1826971) (lf 98964368621620) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 990896932522786854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 909808493555810324) (lf 16040943787) (lf 16040943787)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1116978477548240924) (lf 11074183301) (lf 11074183301)) (node (lf 11745452175) (lf 1117005965339246668) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 945866978798223434) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554777) (lf 8560280135584721895466) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 1116992771199516712) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 105014500835336) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 90165322481672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8560235117180634153034) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 15034023980) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 972858889748545556) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 882782497342423052) (lf 2007269) (lf 2007269)) (lf 3162439)) (node (node (lf 1843361) (lf 1117002670965456950) (lf 1843361) (lf 1843361)) (node (lf 99740291233316286277107722) (lf 846774592856358962) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1098959680724140052) (lf 16040943823) (lf 16040943823)) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 837755298235498524) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 123159127425102) (lf 16107700368) (lf 16107700368)) (node (lf 48934106587207) (lf 134155384815696) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 909830483788398648) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 15034023976) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 134148203995144) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977949) (lf 103358120001544) (lf 123709890977949) (lf 123709890977949)) (lf 3178773)) (node (node (lf 103914386186389) (lf 6715425586424339398702) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 891802892548751396) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 8117450174931155845132) (lf 16040911015) (lf 16040911015)) (lf 3260753)) (node (node (lf 88255274414894044026257412) (lf 123157785247802) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132727140421) (lf 122608834625592) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577896691) (lf 9002812838871671652388) (lf 16577896691) (lf 16577896691)) (lf 123159933378650))) (node (node (node (lf 11476885643) (lf 9150512887853136592924) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 1117005965608026190) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1099000919389798492) (lf 1777753) (lf 1777753)) (node (lf 1056879) (lf 1044946171204288568) (lf 1056879) (lf 1056879))) (node (node (lf 10537312403) (lf 1117012562409111592) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1004411577950584844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1098989367538040840) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 900825490670485556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687948871) (lf 105014500982822) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465828) (lf 7453223277486374420500) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342681)) (node (node (lf 1035927981061849222) (lf 105561438453824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 990895278490615868) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676543674628493180980) (lf 8560199067492894195748) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1116971880478474256))))) (node (node (node (node (node (lf 286725) (lf 123154966347792) (lf 286725) (lf 286725)) (node (lf 31338833174537) (lf 117661166649420) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418129) (lf 909834883244310596) (lf 62127843418129) (lf 62127843418129)) (node (lf 136355885498548) (lf 8117513238520078680100) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 24740957888523) (lf 123155772309532) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412517) (lf 1117012562409111636) (lf 64324987412517) (lf 64324987412517)) (node (lf 189124053770326) (lf 747674506507681800) (lf 189124053770326) (lf 189124053770326)) (node (lf 2105595) (lf 1098993765584617528) (lf 2105595) (lf 2105595))) (node (node (lf 12147925125) (lf 819754091852234796) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311931) (lf 945832893937762316) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1044953867785797640) (lf 876647) (lf 876647)) (lf 3457325)) (node (node (lf 516111) (lf 109963242995764) (lf 516111) (lf 516111)) (node (lf 12027736550504384708614) (lf 882796792805621798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 7748380189865518874644) (lf 1925227) (lf 1925227)) (lf 3277149))) (node (node (node (lf 2483101701) (lf 123154966675472) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1117010368754810966) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 108858027147334) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 8560262118987189125158) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771571798148) (lf 864790088797028392) (lf 85771571798148) (lf 85771571798148)) (node (lf 134702322573477) (lf 105015977697340) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357961290) (lf 81369229328392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067521) (lf 909834882237677636) (lf 8658067521) (lf 8658067521))) (node (node (lf 14496743572) (lf 1116994970222805036) (lf 14496743572) (lf 14496743572)) (node (lf 106115557187765) (lf 1004406080929234964) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 6272640659568023879692) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 1826959) (lf 9150548929844295155764) (lf 1826959) (lf 1826959)) (node (lf 1044953874296258756) (lf 1099000915765919782) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16108044516) (lf 1044916484390191124) (lf 16108044516) (lf 16108044516)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 864776894657429532) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 136347495596108) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 1044946171204460618) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956185305) (lf 9002857882564526833714) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 44531361882121) (lf 1080966172666970152) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 122608700391432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398294557) (lf 765703198936973320) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 8560280157574954451026) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 119852807847980) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1044957719029415956) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1044912086343680012) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 352291) (lf 1008926175512969270) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 97862910869554) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723024) (lf 9003056024455457079316) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 109960826740752))) (node (node (node (lf 1188972292932182020) (lf 864776895999770652) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 102816619602099) (lf 1008923978100293710) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 1044950569250971730) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 909834881834975288) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 117653516156968) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1004392886252634124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 118753161838600) (lf 778331) (lf 778331)) (lf 3490077)) (node (node (lf 88521223348365) (lf 109962840408110) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 945846088077295652) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 8117477196528920117260) (lf 66527500754985) (lf 66527500754985)) (lf 3227987)) (node (node (lf 1026919682161262724) (lf 109964048367680) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249052438445024641036) (lf 122609640030264) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880243) (lf 972867685371543588) (lf 16577880243) (lf 16577880243)) (lf 900805697044971536)))) (node (node (node (node (lf 1106053) (lf 9150395787665754980368) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 13422788684) (lf 57728185999397) (lf 57728185999397)) (node (lf 1513271052884099088) (lf 945863680263340100) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147495) (lf 8560054953404329705510) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217707533) (lf 105557411594280) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524332597) (lf 9150566962934502342742) (lf 64325524332597) (lf 64325524332597)) (node (lf 136903762043081) (lf 76971182751752) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105535) (lf 1099005860212703288) (lf 2105535) (lf 2105535))) (node (node (lf 1237139) (lf 98961684070444) (lf 1237139) (lf 1237139)) (node (lf 68723570860077) (lf 1044912086343999500) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 666609714423037964) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 1319063) (lf 123158725558324) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1004413778718703654) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266859) (lf 801722101290909716) (lf 8255266859) (lf 8255266859)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 1008926172962832400) (lf 4630618117) (lf 4630618117)) (node (lf 1351112876580225036) (lf 119860190216282) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1089990970752647314) (lf 1004421477447696454) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 93463857528874) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956875) (lf 123157382332456) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460757) (lf 76972189384712) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139091) (lf 1098959680723648520) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018097) (lf 1044942872669454404) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 123158187737132) (lf 3959660571) (lf 3959660571)) (node (lf 864795044787683484) (lf 1004411578487455764) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852564549) (lf 8560036924712169029644) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 4362346513) (lf 1117015864970772532) (lf 4362346513) (lf 4362346513)) (node (lf 127557845983428) (lf 1004411579963850794) (lf 127557845983428) (lf 127557845983428)) (node (lf 1966308) (lf 8117450179329202356244) (lf 1966308) (lf 1966308)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 1116978477548273692) (lf 4764917767) (lf 4764917767)) (node (lf 16174669969) (lf 1117010363385823308) (lf 16174669969) (lf 16174669969)) (node (lf 48933972254741) (lf 115455096930384) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933528) (lf 1098976173398556722) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715085) (lf 123158187737128) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 6375997448) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718556749) (lf 1044926379994693640) (lf 68725718556749) (lf 68725718556749)) (lf 3293449)) (node (node (lf 51129237020685) (lf 15033073708) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 860278799299035172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 7453331359479384997900) (lf 7047274535) (lf 7047274535)) (lf 3260747)) (node (node (lf 1400995) (lf 9150449853951027707962) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1098976173398417458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 8560036937906308562980) (lf 17248952553) (lf 17248952553)) (lf 5637767203))) (node (node (node (lf 5033517067) (lf 109961632383004) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 9150566958536455831630) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 990910671653404760) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619420) (lf 1044942872669356088) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46731190509587) (lf 123159127375912) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399583387) (lf 122604942196748) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 1044938474622779400) (lf 1827035) (lf 1827035)) (lf 3178789)) (node (node (lf 103914386137229) (lf 1117015864568119342) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 1004423674189283364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044840) (lf 1044912086343876620) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408215)) (node (node (lf 88859811120682653817520134) (lf 963875879145537600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 127556167467064) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 8117414159328276348964) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 79167790317584)))) (node (node (node (node (lf 1138823) (lf 981894679593959440) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 123159128375374) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 990899676537126980) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 91264834273318) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017453136196747268) (lf 15032746024) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661720085) (lf 123159664623702) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 738671705165299720) (lf 15101272265) (lf 15101272265)) (node (lf 2056383) (lf 8560172059089269456956) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 864791188308672556) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 738671709124853780) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 738667308461096972) (lf 1876131) (lf 1876131)) (lf 3277107)) (node (node (lf 1269911) (lf 98961684267060) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 1004418176765280294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925323) (lf 846758097833099284) (lf 1925323) (lf 1925323)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 109961632088092) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 136352864632952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 1099000917913403462) (lf 64327403610195) (lf 64327403610195)) (node (lf 66527500640313) (lf 846770193803214890) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222795) (lf 109963377033256) (lf 11745222795) (lf 11745222795)) (node (lf 1098977826827436180) (lf 122605478772744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138003407790235) (lf 846766893925957640) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248952513) (lf 1098987168514834502) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361547) (lf 13422460972) (lf 10537361547) (lf 10537361547)) (node (lf 105565801316508) (lf 122605479264276) (lf 105565801316508) (lf 105565801316508)) (node (lf 16443580645) (lf 9002776796880513089548) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 15100813469) (lf 900825490804703286) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 972870984376451114) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 9002920916466635718676) (lf 16175194343) (lf 16175194343)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 810733703155580956) (lf 11208417415) (lf 11208417415)) (node (lf 16107552912) (lf 136347764326476) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045589) (lf 122610311200848) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615731) (lf 9003056040948131495986) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 113263120072744) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 120952655151112) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788973043788) (lf 1044928579017981960) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3326221)) (node (node (lf 85837127663780156267462668) (lf 123159932780588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 860290893927120932) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 9002857861673805905932) (lf 15638257863) (lf 15638257863)) (lf 3178833)) (node (node (lf 88255274414894044227608610) (lf 109963646042170) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 51132458688581) (lf 107758515421240) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679251) (lf 801730897383931940) (lf 7852679251) (lf 7852679251)) (lf 15033983060))) (node (node (node (lf 13624254603) (lf 927827290783072284) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 123159127752782) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1044956066809110620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675216444) (lf 1044943972181000248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182981059645083369476) (lf 8322187304) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 882782499154460684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961569) (lf 1098987168514752520) (lf 123709890961569) (lf 123709890961569)) (lf 3309861)) (node (node (lf 6936696433977169445004) (lf 1008908583192444980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 1004396186532397094) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 9003056020057410568204) (lf 136904835899593) (lf 136904835899593)) (lf 3227993)) (node (node (lf 819750800901554310) (lf 1008919579114192960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 909830485197799484) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305913909) (lf 882795692287361060) (lf 66528305913909) (lf 66528305913909)) (lf 79169937801232)))) (node (node (node (node (lf 7158066364012550996100) (lf 7896134284241535614992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 15034024020) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438002440724053245970) (lf 1098986069003329604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 8560136018197622521894) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 123156979630120) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915996995749) (lf 1117015867520909402) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 846758097832804360) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 990895278289190972) (lf 1958111) (lf 1958111))) (node (node (lf 14563942549) (lf 1116992771199516716) (lf 14563942549) (lf 14563942549)) (node (lf 33538661785629) (lf 1004396185324437524) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990891) (lf 7453223273088327909388) (lf 1990891) (lf 1990891)) (lf 3473723)) (node (node (lf 1237135) (lf 1008919578308886580) (lf 1237135) (lf 1237135)) (node (lf 119310502125765) (lf 1004423674323501094) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 81369229623316) (lf 16846250187) (lf 16846250187)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 85770228793372) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 113258019799116) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 1004418179181199434) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456473) (lf 846774590507515954) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892968591) (lf 100063880069160) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 122606686879752) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 972867685371379720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 9003056054142271029322) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 13422788652) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 1004421474092253204) (lf 1581247) (lf 1581247)) (node (lf 1876165) (lf 891789696731381772) (lf 1876165) (lf 1876165)) (lf 3211591)) (node (node (lf 15100813457) (lf 1116992771199696950) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 1004410480989077554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 8117513229723985657876) (lf 16040911055) (lf 16040911055)) (lf 3383707))) (node (node (node (lf 1188959098322862084) (lf 1008908581581832220) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 1080977167783460942) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 972892974609006674) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 103359462211640) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 136352864600104) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 134155384815624) (lf 66524816023593) (lf 66524816023593)) (node (lf 15034196186) (lf 107756703383560) (lf 15034196186) (lf 15034196186)) (lf 3277077)) (node (node (lf 121506572230805) (lf 1008905284254859310) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 1004411579561197604) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 8560172032700990390284) (lf 16577781959) (lf 16577781959)) (lf 3293521)) (node (node (lf 98967120789636) (lf 102262903570490) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535388872717) (lf 122609103093816) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846332147) (lf 846766893926121508) (lf 16846332147) (lf 16846332147)) (lf 136354475565176))) (node (node (node (lf 13624369291) (lf 123155771981852) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 981902372551442516) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882133) (lf 1099005860212703327) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056863) (lf 120952453726264) (lf 1056863) (lf 1056863))) (node (node (lf 12147925139) (lf 136354475212840) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 909804096918732812) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909216) (lf 115454224498696) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309863)) (node (node (lf 270363) (lf 864790089602433076) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 122606687027238) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110461640) (lf 738671708118220820) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 1008923977160769600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 1004423675799896124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 9002920925262728740900) (lf 136905641320629) (lf 136905641320629)) (lf 79173159026704))))))
set_option maxRecDepth 524288 in
private def p22484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfde27983f687fb13cc1fe42c786860b1a165c343059510a61b2842885fb0d0417e42f586820bd20fec1cd03f907e60e681f883ff07340ff4223839e088a136c1d104d909c60e8827088630d94218442b86ca10aa0fbc1cd03ed0e6e1b0839a88f713c423d447989e211e223bc4f108ed0b161a182c485930d0c164427583a209d2137c1d104dd09ce0e88272873b0d841ce439986c20e621cac36107290e5e1b0839687970d8c1e543cd86c60f32217c365085d11ce278847288eb13c423a4355867e0d52260c4ef098112f627784bc897713bc25d44bf89de12fa71fc3631c7d13ee27684fa89f313b427c44fd89da13f205dc361017538962488e249f4315047984f8d86ca3e327b8c1cf1ee107962a281e49e130d0c7844ee1807e3b820fdc56303f51bae375818a9f3f05740d447718f161dc27cec497135d3e6e18d89129f3317ec1b787390f49388e06a88609b0b36147114f97847a01e41104f958dc21e927c3c053016e3cf2710c5610ab2192a1bdc53f06f502ee02d8563073902de05d80b7003d0dbe1ab836e9b0f0d0c30e8113059110b61b2842c9b0b36146c384591c41361622284411b09389608a8e249d63111475846e98a6a160232fc72f0dd104ce099865f082a12a27afc1b902413d7627884ed09393b262db85b50a491eae1a1811305891ea63d587a89d6b15642be49278476087a2a3c5471eb921ae6e28eb508863b22430c357006603dc7af836e885b17b4216484f924e21ac4308303109d38962788623071e11e2711cd891c4a110c711442d81d610b2493cf8712620c1449342f986820be27c9c18d032e04827c8c195034604827c7c0e1085d3e3627784f108513e2e2b0855d0d45098e0e482629f1306c40904f87861a0c644e74f8586ca03842164f8386ca10b27c0c54103c53dfe2a6804d0ada3df603187938f261b3e3c486ce9ef706e40944f7982260b2a7bbc3610746155c1cc4d6b9ac635ac1f58d709eeb02a411c42fb86820bea7b9c13902f93dc62d1808104453dbe295856c86d70d5c1b5421b838e01ac10d44ff8d6a13fa442c81310de022c49a48319062022c4424f6d8a560dba754c3e107be0f547544f6b8d221a1c3284f69822a11da7b3c18d032e048a0f3c1cb03cd1ce63c487389ecb06340cb81288c0b15143024f6381ae00c414e84451e021b7c07b46e18f121b820efc03903bd079e01c81e69ec314f43024f5f8e761b8e39186e29ebb01040f14f5b8a32146c3354f598a22144c33549bb8ac626ea1fdc4ed016a0fea7abc33f0d7207041aa4f558d7213f23cdc7b50f6e1e6a0f2c1cb056207927a9c36109e613c41ce4f4f8d723d3a7a8c06f04311c4e3d7871283cb00f40f24f4f89da070427f4f4d837204ae05a80d0824f049c0c7812a9e9703ac2184f4980520db402f8f478d961cca7a2c02906d93d0e1b08055017e0e720fdc1cd00b6090c0fd43c980ee0f22385c7bf0e153d060c981a501a11b963db86e49e7f06ec053c1150251028e0518011014d3cf60e681fa9e7701dc1e549bb839a26ea0c1c18301953bce27980bf1de53ce603b83cc9e6f14d479ac5970b513cce29d8f318072078a797c03701b6007a796c113037604a2795c4ef068219a43514f298bba149430c86089e4f14b40ed4f2583720342791c0611e431bc4365c7b10d953c7e06f8f1d806e05bc0854f1b809a018a78cc147093e1382329c1c30dde1cc43c781db06de17dc2b6464f8ca61a243274f178422018278ac21103b13c4e35e87309e23070c14c822503b93c3e0d88124813b02740ad816703513c3611980c10b86095a785c5170a220882784c62702360b223a4c7490f5e1cc2783c52f006611641b84f058b9e17243514f03888a035c07c4f018a620a740ee4eff81f21b7e37a86418f2e1b7a31dc63b0c821a8a1bbc03b06ed3bf627684fe9df718fc32386a28d8f0d8c2d1808107951b0629486cb0d9e1b0436387a10f263be62fd85090ad93bde6cb82ad1b513bd6156829f1b290bde33382f681bb01d411d822081b7037406d81a89dd711c431440078a9e001c2b686fb9dd61bea779c5c107f50dd61af83749daf07441548ed69de3044c0904eef89e60fea3a2c7890e893bb63d787488e7b0d7c1bd46bd8d7a1cf2003c0070002153c0f64ee5800e00141418ee49dd71ebc3c74ee186be3b82380c7af0e013ba639f874a8ed304540d446c58d8a1da2773c54d07091e4636087909dcb0b8c2ec82648e2f1b1438b473f8d821cfa771c53b03c50de61af83788dfb1ec437e4ee18a860dea76fc1cb03bd078e0e581e29dbb1ebc37d4edb8396079a2d7c54f0ad916ae2d785110b55045e08c8117003d3b66088810f003d0f9604783e49377016c0fe4187830e060c32e82e7117b19d4306c71d0f7e1eca1a6c3390699181e30685130c0d22d645a82db059a0b6445e48b5916a26ec16788d0916b0b4416e88b49daf037c2f182709dab06c408981289c7f04dc09d83cc9bb306440cc817c83b3070c0ec4281850238fc6ec8df304f6391a140c281051e09e41458ddc9bb309fc1498dd89c7f38fc140c28105060a646eb42819bd60a047224e3f9bbe38fc1438e649da7100450b4ed180a6015c0d44ecf80760dea766c037021534361ab844f06d5320e7668c830046009c6864c839d9a325c0168c829d9b009401580311909) (ReplayFast.packedGroup 6 0x17e40788dc49307066477749798cbe0552390c6e70e41203e097865d1f920552391c1150f89129e36b873a88031e44399417d8802129c0be89af0dcb06dc7f2417d936605f440784010366129c4c88faf135d05f60be84071335129e372880f0b56129c39189b4894f129c4da4913816a16e41c483fc894f26bc372880f0802266c0d985ab04a2260c3538913134202d42dc8eef07621ad42538efd091a269a489c991135e137427f89ab09120ecc7d848b180760dea391c2511f36260a32ac1b5200510063918401135e06fc7ce84fa8803100432a89b290ab157c1cd465593223f044d74401933621547dd8983035a26d47dc87250e0a1a9c18e84c30e4605f47d48401135e26847df81bf0caa197432d89791356050c17d82150256021411789128e47203c372c9af02fa266c2038fab136519d63728154895326ec1d643e5892e3d3a0bec17d1ffa260c4898fa9136a0c6c458417d9ffa260c48983e519da06cc7d489b50d4e0c6c4d7817d1356196c80289b30d6a13f477e84c31f7e19d44d1817f0f721c8c24684a9082a269a802c5c30b553ff61f282510b5505f609d84dd02f93c2e76f81e100223c2a676c855133626d47d4891301220c946a888b18b5617446768ea11162077c1088dec9f9b0e341fe496187120e9a1f2cffd135e06dc1f284fd0d6a16aa1f2c9b51f76260c40781af12260c6c3539005010a09ac05589a11f9a258477983b1069a1cac3a984c307ca266a802c913136a3eec4c1831b101e3ea46a8808f1335400e35b83549ffb3ff44da46098a6e18227fec913101e21540458ffd13063eee7dd89ae89571c8c2555001869a05547ffc6e70e553ff640781ab1f721cac37386db063a060c26a899a9ff73f541b74ff9822a11ea173c12f05cd04d609a8137003d0b9e18882e68f3317847c245c78f32171a3aac6a706363f6a1f6c75507d93fde2f386a29feb16cc11b4f73836a3dca7f9c03d1db53fc62b68fef8f221bc27f6c02f012d3fae35d86ef03b93ee618e8fb89fd300f40904fe7825e0b9e32e82e69fcb1ad427e4fe38b32087a7f0c54306f11da627887689fbf1a9c7df4fdd8f461c927edc1af011e09aa7e3c1031f8d3f6624680a69faf00ec1ba4fd58df21cea7e9c19f02413f4633484c09f9f044c1644fcd815209aa7e5c037013d09ae1a68f99019504f6331813d04d60bf27e4c6750cbf197c3dd4fa99f5226ba7e3c0fd003d3f0e0c88fc29f8b0e2c2924fc3833e04920c1c18302a93f0635a8f269f7f0d3478087249f7b14fc1b94fb98d4e0d327d5c6b51f553ea62d586b51f5206dc7dc8efc9f773d3c7dcc49713213ede09d84be9f6b158c1cd4fb3833203427d4cfa90d720cda7cecf9d13213ec625389a69f5f125c27d44a7898613744d589a30cb6105433a84a70e461ee27d6c1bd09f9061e32e8675030e1ecc38582369f573c9c4c84fa993223c9c4d74fa7828619a425f4fa58d5a0d327d1c4dd09f93e6636d872a9f0f0d3411887070e513de629b85809eeb01dc052479f8e5a1e7a7b6c6bb0e613d8e0df84fc9eab196c33a4f518a8207827a4c6c50e6d37de1ec8df69e8b067c0944f27892e3c460de8efc9e031e8c33a4ef580f202047774ee78a6a15f20c5c18b0dd93ad62dc83fc9a1b14bc7cc49278a6a3ad23e2c38908f11f0e00780190215194e2978652813b00dc04e47c186863de23dfc3571e911ef60e68f868267139c09947b780523db23dac1cd124d1ec619e8f748f5f13b47aa47a783863d8a3cec3571e891e2e2c88f5086b30d64773478980623c023c0c5311e210efe0e18f26869f0aac77a40dd839e037219cc339069d08de19e82368433071c10c438786b60efa1c0c359070107be1ac8386838b07140f741ed838a07b211cc33d047108d619e823487770d6c1dd41db8386076a0ebc1c303ad07760e181dc84cb0724132434b86720d2a1a4c33906910db61ab836c8e5f00cc686436986ae0da21b8c35706e1107e1ae841e87070d641c1438586b20e1220dc35d0835108e1ae8422883b0d7420e44ab89ce12aa1f6c4eb07d9129e27384a68e5b1cbc39647118e5e1c420c5c78b03151b9e3c586e68ea71e2c3a947238f161e0236dc78b0db51be639186f88daf1c8c36b46d18e461b4238dc7230e351dee3c4877a8ebf1e243af46d58f121b523b5c7890ed51c3e3ce870e8e0f1e7438347a38f6e1ed23bfc7b70efd1c163db87048d871efc36147558f7e1d5238ec7bf0e391e5e3cb87a28f0f1e5c3c347798f2e1de23c2c7a70f091d6e3d3875a8e9b1e9c3a646d38f4e1b4a3bac7b10ee91d663d887588a1b1ebc28646bb8f5e1aea3b1c7af0ec51a163e286848f1b1f0434246ed8f861a12361c7bd0d0914363c6850c83171bb40c5400d8d86003235fc6bf00191aee35d800c867700fc39e42e586760b92173c33b05cd12a627384a888bf13a422f446189d211821dcc35b07710ef61ad83bc876f0d6c1db442186ba10827cbc1cf1f2d0dee1af837a89ff13b427f4ecf86be3b3a7b4c4f11ed13e3e1b28f8e83bf072c0ef43c986c60f227a5c5ed1e953ce61b18f389e0f0d5c7834f3b86c63cea1bbc35f06ed0bde1a082f684930d1412441e1839607821ffc4f307fd08760e7821c8443073c110421f839e087a25cc4ef09710dce1af8372879f0d8c1e743c786c60f1a1fcc4f307f1)) (q (ReplayFast.packedGroup 6 0x35c78c4b1b8a7e0dcc0208021198a2c6c685908b087234241cf8cf71a06423c84686ef1dda33642d6504b8ad6170c2d44cd98b0e16642cb8cd919fa01ac1ea904aa11f089c2d6859919b1422e0208cc50a7e422a846c52d03ba0a44675508b8b5a340c2cc859719b233f411383d51285422614b814d1dfe0772668c59707952c6e06b853f06e600440078413074a0e846848d0319ee10e422e908907aa33f42cb83cb079a0fa4676849f163615242a88cd0a11341e45204f198dde1bdc3b186e108423c6478150878b460f32668cf3d19a1421611d8f3ca107137c09d84e2a103137c271907f8276130283ec00b00c541ee2a6804d070941262a6904896370e0458d841ca0f3045423a5077875e0e5283ac03503b9322e0168027191541ce01b810b00360292838c4ad1f1d40060d69000a0df03642ed8420a0db14f4835c5970b5941a629e860aa0cf0c1c4854abd8a7a2af23d6c72d0f59419618e8928a0c71c4c13150618a22147c30149cb8622272a82fcf0720bb1cec37180f6a0b7004c00d80a0a0b3005c05050578026006c04f50558a26147c2d650538096018a828c6350bf5413e25083bca0930134824504d80c21e4c2b5504b87d60eea824c3eb0709411e2a6856aa08b17847c15027a04e076a821c29303b54106014836f1e8e018281fc213005240f639d86d100c5078e00781e281d703ac1a1834503f240ee28790398a3216b2818c2b920620ad281bc53d0c06147c2d250358a1e40ce28c85a8a0630d041a180df04e940b62cb8f3aa0531784810c53d0c053fc622c8e22973b00d45ce81da9e4300c41068ffc974718ac30345699fde15a25cec6f10f2225c25c8cffb03b52e3639c836e970b01ac04a4b81804e0a1c1df4b7d801e0de25bac59107752d3e007873c96371b143a14ae98a5a3fc41df48439e4207623b5c76b0ded1c4650b840310311b7e2b1805b03fd1a3e01882910dbd09b62cb8f3881d7408458d80eb170a00fc39e80eb0a7e2e12075cae9173a03ac1ee8b9081d7210c5a780350a662ba45ce9021163609b413b80eb08a62e8c1578b810e2240a2075c843169e00d4299902116361a3c136827706e21cec39b86f90f2e076c0ee871117020abc5be8ba305be03ac2fd4ae990862d3c136827716ea40b45c28533006a077437b873906da40b45c28b9120422c6c1ef83d115d22e34817c03702e23dd2816d021163640ae01f837aa0530774813c6f70e720db2812c6f70daa025a811c54d070140462568f38974301bc2c883bc93bf0c1418e89de96eb210c5a78341067e1c4480b8b8116ea089c57481750665273e2e885aa92c70c44490468f96fa210c5a790111742083c347833f111d1a3e8088ba104da0d04347869d068a0cfc388901717022dd48108b1b055e2df45d1864b0c6a273c10b8962a04303b4807501f874a0dca80ec64516f3178430140eb8bb203ac5bc501b874a406629c8372972b14e476740eb86820d0c2ea85d704ea03ac5ca5011868a0cfc2e882548e23210c5a7822520311a16388868490873e84421484f8a8a078a422c341068a4042421c26d10860aac807484395d209b41a0819303360cfc5c0901b10860ac458d8177029a2114423830710a1210e5748b8120362df40c9819b06860cfc4278b1b02ee0534421884705a620ca427cba316fa09b4347869d007a3b8c5d0864b0c6a0d0419f8105109d406e114901996ea405e1a083451fc53e5607b8f950bf51bce36986f2a02b05c4766501180ea087236fc0f70dbe0efa0f7c54d009a07ba806c0311fef03dc36f81da92e315347b7495d88c63e12136c97116f209b44ae4edb8bf626ae3cb86f492e33b6c5a78ff712bb0d0c1a289ab12ba0d044b88907042e3f8c5ba412388fa048a55ec5e10c1526ae4d58b7d201a1a3c34e90110c9a126476d8b4f157a0834457501196fa3b6c5a7900d13561a3c0c9833f20220b4c1078ba10c8a3bf44c0501193561a3c0c990111dfa22ba809c5e11f1d40464d5900d093622a276dc1a103263b6c0f281209db726ac76d900f8342064c090500d93560cfc0be8b7d05aa0b5c4534edb974600f476d853b174240340be863516f94036347869d0c9526ae1368b7913562d3c7fbc27b16f926ae1368b7913562e8c13f8b7c935709b45bc81e5163609f45be426d86820d0c137826d1356144c2f1801316363b6c5d1829d169d09ae0d7826a9fab3f540ec45eb8bd63fda805cd9f1d060a746f25009811a06ac0aa4f638d6a3d8a803c1bf09fd400e0cb84c09f8b3bbc1fe83c11f893ff60318fe79e42076a7f2c04b0052018c7e6cf4706d53f260a1866909793e6605780b1003d04b67cc833881130224096815485cb04bc32e82e48f5f07043d74fbf837e3bf27ddc325042e3f9a7d8c53306dd203e188880e9e5f01d40e78f2e8c23184431c40e581d203940d441259f9e044c15081249f5f04e419581769f571a9c32d84c91f7d3ea61a0813903513e7605e85b91f993e6e09c82fa99db170405f83fc8e530a947f946c380ea179e2cc82208b8f179c1394237842e0c0c11787030e0e1c2c39482370cfa0d322c2c6c30b8d160e2c1850f0b09060e0d586db0dce060a4dac04b038926ce3908152935f1a4431086271f0a12f24d5c0df04d9269e08d84789347045423c4187842e061a4d0c5e31ec1266e09c817a9323) (q (ReplayFast.packedGroup 6 0x2e9e6108aef182210f42508b9b8d1a1a6c32584ef150d290e27884f3173602ec617494789422a123f5c4f109e62e9c05d8c368f9f1284543441981be09ca1bfc09706fe008c56c437f98fa2bbc63285d7162a14a4622806d0f9e40ac60c844107b213c427784f31482290c51c837108320ed41bf87308f9f070c0e48b6f17961a562a08728898f13c4279854f0a9a105e5cf80bb1865025e58a87eb1dc2327c04b841718310dfe776835b06fe0eea20bc3d9005e2c542958cad18ca01b41ad84f109de13cc2638a41148628e43e78371082e10641da873106ff1aec286804506fe3072263c3d9195a319426384f109de251c20a8944898f07945b7841f844e2ee429e87a4812f327c0368cad0d2a0f6c653852b005e107c63c836d0e761b5c29e84c7012e07945b482270f4a2ed2263c4ed09de131c5294c7987b631e220fc43b083d329e1ed8cad09da13bc60884a114a5327e6568c3f188a3024640c3e3087631e62768a4498d331445698c2b018e208e1f588228fd732b404281a7032a06742778b43166605e459d84a118d231e455b8b3701a2031c3f54c7996662d0c6568b3b0942021404581a709da065427780d1105d31a625084ed09de255a0eec52d005a0772624c4a120dd30762a48f5318652f362f180df055209ca5a3c53320e91e363c68060904301442a88384903f13c427784f3103e10544104b1589e213bc58a8c6906ca3d2c577842b1f1a32b45e68b470026034c2898c810512253463c84570e7a30742978860962b13b42778b1509be31e258acc4919022acc58a4b11894210f45884c49929a31e45598c4909422c4421f843b168e3b8460e4c99818e0fac4104ba38a3609c258ac43d18921284588c4ed09de2a12584c4ef09e602042d183ce83cf15140f34afd89e213bc651432f85d20cba57ac3e306e12bb60568ff49563120c456c7750e651e3636986cc8b5f2c44295878d15ea32645588aed15c600cc65c836f0e661e442d7862b1972181c58a829b11592bb65588b1115da14f457e80351fe62b9a57ecc99193e1b443ca8ba30b5d2bb65778b09162232642958b1515da110457e836e95df13c42778ca695db2ac401a8c9b15cd2ac6576802915612bb613b8b11193214ac5778cab06de1cec39986f90f22076c2d78ae70c6a2c5415882a715c6388c5764cab962214ac65c8ae309e213bc6558ae7056203fc58a842b08822c2265cc45908862c545848cad8bc23e32655c27703b61bdc3678c9e994f03842154ca386ca3d2a3c6c78d19332bbc1098ab08f1b1e3464c852b06da1cec39986f90f2216bc6518aee994b0a740ed4ca38c5618d458a860704ee0ab40ed8ae695fb1cec3688c9e95d72bac57e4c9f89e213cc5588f1b00c62bf40258aeb81762baa64dc5411fe5326601a803315ce2b8c58dc54105563fca3c6cab30f1a25345864ab389de13cc4b8c597078d253627684ef09bd16be29584f109e625c457e80bb0b5e2baa3c6c3d707c62c023c0c66902860bea3b3c05b1f69183e3578650880310042b545b1831a3eca252c2e10445116e03683db209d0ef62cc876686fb08ac844421b807e0ef4657803f0a7e0dcc10d837d0f4a32621bec03f086e32ac1cf8ca3074a32b42a685d70082325c29881c300420d74113837d0a1a1bbc0ec820f19390df629f85870b59086e2eb8041007e325c29f80210026003c3208c990436159c03582270b0e146428f85950b2e329420f837d094a254a1becca50bae14c40e18413093e13040a1837d0dde077413b878086fb0d7477687630a1a0e1c20d83e906fa116c1ce8ca2894b0bfc2eb853103862acc55a835d129a129458d81dd0dde1bd4380850d0f2e08642fd85b10d4a183c780878c96370a4c64e478184e60a1c64d441f8826130c660421b808200fc64b8c99044e14c40108c9f05321e0437786f50e021e5c2fe85ad0b0e165c10d8ca50622107a3b3c2e9044519062cc85678a7e16b220fc06d008200fc64b8021083e0f54653441f8a620a64115902503b90ef629f8041007e2c6c222856720d632ec1de8cb7053632f41ea82b9132d0ef63b380410ace008429f83730c8241ac65d806d088a175c06b800f0f4a32cc2c883bd09c2137c0b68cbd07aa33643a8876d0776107c1f483eb08b632e41cf839d09fe40ca66cc44514921b8c78185f5148e16ac66ac49509fd0ef60208cbb00da11142eb80d7093e0ef23b3c0410ace14fc320906b197601b422285d701ae051c3d284e11966127c2c883bd88421d9c3a683bd07aa32f2669c633090119060208567088a14fc3204cc1897212841ed8a428c83330420986410b5a16542cb8cbb09721284521464187c232f22b3c4450bae035c29f802103860a742b38cd91e061b7432087630dea10843c482270b5a16642cb8cd50942334a66cc5670a7e053c3d28cd50f4f089c3d347a58b3216b22b3c29d0386111406b853f0076008466c8789044e159c3d28f03028e02440458d0910353c662e88d0b8b3216a2684c3730b5a16ac2718599200e0e9466b47a58bae14fc1b986dd0ec6108424f85ad0b56138426f8599036e335c1d284fe8acf070c66c8789053a14c40ed84450bae0d742098d091e061b7437087a50bf6159c2d685870a1934260a380910116206c2d684e109c616542cb84c1037e3eca681c23b0bcd336614e84450bae) (ReplayFast.packedGroup 6 0x13c42798aea872f00d45c8414b89e213cc1cb40c380921afc0238b1509de2bbc0618b6915ce09b4770894d16c62d6c5b7852b07ae10ec1b487310ec631240a58b52898f01d4110414b83160122062c59901b9030e02480c504ee030c0a5894d17da09ec1458bcb1e3e2ffa0a5c049008e1dc2061c0c5162a14b4024804709de1f3c0a5826d0a16131c604803508760dbc399879117be030c13b852d041e09ec2b68bc50c562682285c27715de2f9c13d828b17923c7c5fd44c789421f3c06284ed09de131c515827709e213cc1d390770a361a3434d86511ec1131e06284ed09de28ac24d82770c0d11763688746818b01240238b15018a117440b862b15de13bc1368ee1129a30246088c190942131c277826d1812307429684f109e630341f58c0501762e24102856d0f2a1be40ed8027158d131e27684ef09e629b222ec0c50c5601245778047162a13c427784f30b5e09b422e820f040a25345f68b7f01762f745f38bdf17c60fac21d84a114b5117601a852d03b61bdc37887390f220db42b680c3129a0f5c26340c5962a14b40248aef008e13bc062845d006a16bc0ed826d0dee1ce41b6836f129a142c21d8c4507a2315a22ec45d018a012458a8ee10a5a2bbc0d1869b183a30445c482cb17b23b5c5df85db01b20af413187150e2e1bf437a81c50002076a40fc04b1ff91f3e770804888bb012457784f109e602ec3e7845d1dc2304222ec4f309e202ec3e78049008e117440bcee115f111767708bd91dc23014277826d18122c5427684f1129a3064250845d182a0eac24e445d89e213bc31b845d151d1f3e0628b150a5a0124577804709de00d42d781db04da1bdc367873906da0dbc4a6850b087630cc78d8ad88a1731941eb8c3e829716bc57c40c5818a2c52024c6bf008e2c545718b190f9e14b44588b2b006a208439987910e761be43988eed0a7a13bc1368b33029613c4279881f0a16175440b8b1f00de2cdc1e883bb07d62cbc05d8b1d00923dbc0ed862b04ee3d82410c4ef04da2ccc1b683d7129a2d0a40fc4ef04da2ccc1ad852d0386052c39887330a1a1e442c88817163d1f3e5a6804715c62c5435f8b19166e1f3c4588b2a902f14b40a58599103e412a3e7c7cf09de09b4599835b0a5a070c0a5803507a20db4398873b0a1a1be42c38591163e01d4111881f03b60a1c14c88171641207e10280dd16390f3e27784f300ee0f3a40bc2e9164d1f3e27884ef0bae176459d8ca316411dc62d7902b15f11bb601c884e8d7f011c1da8fa115c51a56295845306d21cdc39987970f223be2023cab3008d0776115829903b918b61f588208b13153c025820b03d9129e2968f1488bf14ac1b6445b859207da023c94d008d10ce2cc8222876b00f47c043978a9e15341bfcb5101762d7a0c5c5e3055241a20a4c5e320d1031610782111581025e253836c809f2df41cb404984162ada023cb1509e213cc04b804716862ccc5a6852900922cac017845315ea1cec36880c5009e2cbc05d8b1d156e012c1058062809f2d345a18b2b08a614a40178af50e623bb41ed806d08fa013c1dc83eb166d013e0a584530a5200bc57a87370f2e1cc435e835b154213c427284ef0942128c59d83651e962c840e485d9029218b4318850d0b120ed437687710316117c230804f0709062e27684f109e6299a0a5c4f109e6153c2a68b1d01762cba0a4c5d90bf609fc59140c5969a2d0c5958453162a1a34276869b167e19243198a8880932d3458a868d09da1a6c0248b3f0c9218cc0c5404980922cec2508085034e06542778b37018a2adc068814a818b2cdc04281a7032a13bc279839f165e2adc0688c9880930d7c036835b09e213bc7a58b211f1a10ac0e4851b01a600647a98ab7165e2cdc01183eb009a1afc39f907a808f025c04281a709da0654279837f008e2bbc02480c5029216341cf80d118d2025c1bf8047009203140a4858d086610f422d458d8d1a1a6c3258f5c88b7317404281a7032a0e7c61b80d115be0fac063881e8867025c1bf8049094203145cd414995de1a3434d84ef0c92052422d84a108662a1a22dc4ed18da062e2248a88829313bc63a8c61087a1f3a062c37f012e011c0248aef018a05220a5c0c7102d052627684ef029231d46368433128d052658a863316223182062c62b15de021458a81a709da13c40ca84ef09e612741cf80d1018a31b456f8c5d186e128464c40c589de13cc31a8be717c62f7421e84a107d6296a024cb15189a0314024863517bd0316346869b0c9501266268aef187e10f42768a88808f0dfc04b8b1515de2e9c1ab852b005e0f8c0238049187e313421d85d706e21cc4061850d038607245b186951789030e27884f30a9e15345c780bb184901261f1802f162a14ac1ab8aef09e213cc0618c6d0092114c3db873b0da230bc78d8c2b01763f945cb40c387c600bc21d845b0e920dc2024caef15a5011e1bf8097174e2c545778507029630fc636806d0b1216345698aef008e031c628404787c6114c023802f0a560dc439d86d7018a1ccc3c88aab09ca024c0a8814917f62c6c5b482111842410431686310092062a023c52b008e030c8208c2f84262f9a0a5c37f012e32045d340c587c600bc0a580c50125308629582110ad92e9e58a8c0918422e9c31a8bd8983b13c4279854f0a9a2ed65c480bb1809)))) (q (q (ReplayFast.packedGroup 6 0x216e424830310b530be0908127022a1272387c71f0e1e2bb2615ced3146130966df84411b5d308629681588d5b1ab419c4c1d8a6605fa2e2c6ad0b89305635685c50f3e3e920acc22702b130460c7819f01a1278e4f183dd07a63a424f1ce9d07a23a5242fc9e3060e0c7442f49e393c60c144434c05891a3bf25fdc3d91cf5020e0cb819f01063b625fac4dd1f6d1eb613089e08c231eb4308472389221c8a5f7c1051f112f061338bc105f1210e421806296f71a4c34c8b7a83af3fbc0eb434b8d560d2a4e6c869139a0c445004be78ab60e725e4c5e304e1248605a83f88d3f015c34f46a1862e248234fc6a10d261a7c3458bc897c7166c1e546058bc618125efc07300e206a25eec3ab075e12441ce4bd980fa06a24d1c49113452f267c581fe973b3b645ce801e978b056c0524bc1832e0b225dfc00f002e02925dac59d043d2ebe24c9006974f037c80a4b9d81fe04825cdc18f08ed197e269865e972f12547df45538aa615f24d9c2e5062204bc4d94b918b2616a25c7c0271e46129a346c5bf0d192e2e1b2836108e509a61348fce97131a2c34c85ff0c992e0e12f85ee970304ec2174b7f8bee17d447b4a5780f2088251bca37144617dc4c9499d94ae17dc4ce4b7b8982065c23d465f8ce6197c0a94b778bf205f25b4c31d10992d8e174821e96bf13540ab865f0cf12d6e046884896a7122427f4461821a11825a8c04d03de117622e8060969b35bc31a8d7080bb3f9c02e4b3f8a9a2ba259dc03506e11e4e0268793208d0b2e01384a7009a3c8a08dc11b05951bce01a81da82ff00d40bf42eb81ce0baa0bfcfd5156d05660168b850de607620abc15702fe056259bc2e906652cce02b81fc965f050c17e4b2b80b63cf237dc04b125116262a785890df615aa19ac14302760cd2235c05908d60e6a175c2eb04e52c9e3648060964701cc0b080a496430bbc111495182ea028a3c9c79300c1243e48789530bea2542494c02900c23d1c3ce49218bea0b6c732430192420c5c1808928924324841858932963f01d40504b1d82e241ca4adc5f90bee256a58cc1b302ed2c46200836c906b234c192883495f3226c419831d111d2bd600b82208ca70d5c32944ab8d4e12aa1bec02d06f91a3e109868e95d714ac5ce4ae785223c824c8c4d313212b8e2268a888ee3154c3b849478a5a251a285c0310a152b7e29e85a695a700bc57a4ab78a662ada253c027094d2b2e01a8c8a85cb0c441724ac7836e3e8a0d6c1ad1f712b060de8fd88f6f0d5c3db478b838e1e2a3c4c1c30f112afe07686be957702d475a4ab7806a0db2555c331066e04e417e4aa18a561e72544c52f06dd2a1e25683cc9487036c08547cf8a5600d43e749a78c4e269a4d5c5530aaa1a8a410c5592109205e26e86e4897b04ec25e47eb836e13ea3cbc291052a33123b8c5930a6a149202ac05503511d160d980b103511c5e075820504022fba38acf8b1da207f237ec5eb04e51bd627980b503511a562748a948d1b16f4292465b8bc6180a328c07f09660f32264c075044512ae264865b1eaa3eac3dc817f095506d60da83548bdb18d4149820f0d2916be1b6879d006a2aea2c6c0311dfe076a2a2c545055a0782285c29103b5030e40b80c2886308ec10e437f8bc64082091c7450ded013e0128f1a809301240278565102e1afa027c4f109e60dfa024c565009e01240918aef0e2d048e2b2804f008e142c37e80270a5a070c0a5835d0b1a1fac2eb8123171610c428685ec8863161c1e788211849048e2c687eb0bae0d7402781230aca011c285852d03861bf40a584f109de13cc05d826d171e194428685870b222ddc03a82230b5e1bdc39c87b70ace10c22d7c6fd004e14b44a385af05321bd417487968bdb1bbc34689468b1b013c38a443189e213cc5da41238aca011c285804909e213cc5778717024602ec06187eb088222c460241238aca0124577871717161c543f584370882290c5c4839f0b19013e27884f30246290c21885ed0e2e1114221843f0fd61dc405d8b89073e150c0274771929a30ca2f6c4f109de32b42158f8d0fd6004c00c851b08b23d4c1bd8c04886310c437e8027042214b43b88ff68863035c06a84310e2e17b437a479789e213cc3cb412381da06540d181229343146c287860a81e71bdc37080f2886313c427780d301ae10c438b48218b2203745d746518f1e14a40a588210ca218d42b64821841e1942252c71303921434132858709491dc614886508deb13c42798770829715342a786f5034613c434d84f30aca194441087eb102e1afc024814b04f6268405d82cb1dae2dea4d0c6f504ee15342a78565008e1afc024850b029609ec1458bc11e3e2fd2410c6f50aca0a4c14a8820928f08440ed484f9356076a410c6bf02951e5e5fa80bb17051dc65e080bb16f51bd640b86f48e2f13c42798b97017630aa37ac6f50e2b159406146f58a9e153432886fd04261c5c57e85010a9215943f58817008e1afc285814b004e076c37b86f50d9e1e5c45887150ee230742208c2a902f03b47c847cf841e076a3b8c5010a12414238bcf9103461a6c164854f0a9a194428085490aca03b435f814b041e1bf401381db0dee1b3c38a8b8b00c601140fe47159ea6011403146fd89e213cc56580bb157d1a36149865189e213cc5ee80bb16fd16be1088b808a17) (q (ReplayFast.packedGroup 6 0x312c63d8597150e004439e43818b2e2a1a027cadd17e213d460f8ba5169613ac27388f518fe239c204840b0b86031c5898f3316e6083455887470ea2013c36586f10a16140c1db8f371895013e29c804f186a0e841c048e791ea31fc5f884f5183e239c1068b731d0f01047714ab18da208340278c3507423f5a038c07100ee3bba47ac4f5183e13ac5588bf10426239e27a8c1f0ec21b4447a806491c713ac27488d511c60e244734ab1881623d60638e8687030e042bf855718691cbe27584e9204513d65f88ba5169600cc275872f18e613d463f852b06da1cec39986f90eb22ab42058b730a822b740638f31162513d627a8ba5169600cc27584e9074630d456e804d07061d1c35e86d10e62017c55b80c71da62dca27ac8f518e613d4558853518fd2ac65d28b4b006623d463984f50a4e0db439d86f90a822dcc5f88aad841e142a47acba516961cbe274844f15621cba27acba5169600cc27584e709ea31ec22a836b0e6e1ccc3c3875909b2102c0a3814f0182028c58944f5974a2d2c77c8c6b09d623d439987590812170c27a438189d613a41c085490afd13d655684e709ca13a45048a0b140e12bc27a846517221a8a77fc06d077123d65d28b4b1df231ac0198aad06da14ac63f84e709ca13a45048a0b140e12bc27a848b08ca3c1447a4ef98066110c1b58ef59e923b4627384e901ae1072743c8b1162507be274839f15ba07bc61a4e7b809a0e0a5d2cba52056307a5d2c4eb09d23b445b9853315ba2e9461a804d07061af43988ef90f3930060b78f74977713ac77a4ba59da22dcc56e8e7b174a26fc27584e704762eec77c8ab71e021cc439d873318e63bb437c87591dfe102c63f80c1018e08442538b131d0e089401b800918020ee40b78f7518953be61e88ef918953c067688b7315ba39ec5d2805b06c2073427584e7156e1cc43998eed0ec61d6420580c7162600dc780801f00d201dc1dc8c4a9e03139c27480d301c231ac21a841c9dff3b445b98add1cf62e944df805b07463ddc3b38ef31df238bc2e1858317e2122c10688dc9df30f7c1ee8b13205e31ea77acab70e6a102a717c4eb1c5d3b467688adc9da73ccc5894ed1807a13ac7688fa116260f7c20587590e662a847718c7e9da3031c7d08b129cf7012c1018e7b0182031c5898e879d3a0f7474380a29d3b14cc74ac0291d2340f41b64e8782e231ea73dc5330406012c626892904ee0f7c1ee8b13163a31ea735c02300c1381e025903e96ef16e477a85e68e231c445054b5b8686187435145758102421a1ccc05b073113ee0de84fa8ae715d42b98524946f3b440ff4a21811e2d6a1ccc56307311c86311847885cf04bc17387212011262e51b8a49131617d45104a498be62dda2f4c5e90bca1a8a523c4530882381a2c6c29d0b19265e52489970bea291a717cab70e6a1022711c55903f91836352865d05ce1834339441188221cd63ad87348c23177c2ee86a2867306bc3558611067105560d583250116055270dc31b0699386630c86170a49383e2cc84c89c171acc6674dcf8c36372e1c487c51b93067c1fe4dbf8af2183a6d7c48907120eb200ec01d079935c60ea823080cf186c23c406580ce00040324d6586563e6a5bfc55f0d4523d64d5857a8d0b2dfc3424137820603f41a280b7035204dc7e3468582fa23d42fc8902847313ac19e85b30d0a08e2096c12d019503ce01880f303b5264e6b2897d0636264a6b2c313064227aa484c90920ce245268fc03f06e90f1e2cf83c69a2b16542d34ccf865a06d2636c1bd093203ee3588efc81eb03ec00280f4972f14d42e890330afd1816153860495c700a45714947804e251a595c6b1172d09a631082688237189c08d49bf8ac62caa4dccc6d146522e645c89bf137227c24dfc2d305be26fa4dcc2d7137126f666789b7937a0b5c16f89b6937b26f416989e89a1b350c71782271bc934261f183dd1a8531b66368a1e89af135c3c2c7850e6934161eb8d6499e7089c71b4cf18a6600d48134cd99a420f4468f4cd79a2a08a46e4479f837e04aa356c79f0d59333e46588df05aa22da643cc930412321a663c88f11320b5444548b991d6233416a88b8939b3374709820b1cc5217e42f89cc8f3f1e7c2e24cc5919e22ec16a88fe96eb01bc5ba4cc3845608946934cb39a46080c6974c81990232141148cb2990333041138c809983321c1028c929973348c1058d1499633b647af4cab968e14cc01a8ffa995314bc7054ca79b3236a42208da099470b7c16b891690c3035c2218860993f328c64f8cc31962082465a4c9f993e083c1008cce993f327c6744ca39946084c103820d1b9d328e6518dcb041637a2651c2110406386a2aec55d1e7932862ae82431e79327e1028cc89933326422c84431d0d326673884451cd5322e6458ca1195211046574c8b991611642218d04991733cc2228cf0989b080c6264c8199ae081466345fd8bae17f263ccc7919de32dc1028cca98f331e46f8820b1b9931e610182111c3d31d63a483ba98db11fc5124c699ff21272615cc2b141531867408e170416338a62ece191d12082c6734c5198a2082c1088dc898a337541018e0e989b012c02ec02700b9312676c8128987f00cc22c8d0c986f009c033485b90b62194495830d1391054e0a98fff1f49029e24880a690b7216c18c83051245) (ReplayFast.packedGroup 6 0x2212293c3d5090741ac60341ef809e14a45ac8ac5004e2aa45ac8211004e013c29484e90dde1bdc37886bd0d9e1e443978c0303de304c2418c0f08c6281c3b38b870a9e012c2b5840700c1120e37b86cf0dde1d8c27384e90bae41f421141ef8dee1dec0f7804e800714fc00143b98c3619220f7c63309d2121a0eec4e919a501a637b86cf00c9017606380648007013c001848300ba01a204fd005081d017629a8c1b0a822d6402e8af70a4e16ac56685c309d61bdc3af8413081d01762a08b590a6a306c275805d17e605d44a885ab0182170c20787610df20944562833704ee251a02ec54116b20a64562854116b214d460d85110a4e13ac2738211128e1bbc3788eed0ec61e4404f8c0700ba101c2b585070a9e0e1c5c3806f01ba2eb202ec535183615045ac89470dde3bb410885110a4e13ac2738c4d00ba2e1c00480dd03de0e1a034c4830006013c0348bf303ba0ee457b41dd80d22fcc2a08b590a6a306c27581dd0dee1d7c209840a877315045ac85351836144429383b9044a16ac5d685c30d8603741198b87158a08142c443b989d613a44a2893512921cd44a040698a822d6429a8c1b0a4e13ac274806907722bdc4a88945126a250448985aa877313ac56686f70ebe23d2034c54116b214d460d84eb00d2301c2d585c308121d5c35e87630e5e300c04f8af7044e2eb40408d03170e0814471409f8a2201dc1369011013e3cea034c51109d6139c5588b73076e0ee457b859100d22eb41108951049e16aa558c4eb15621d2a566c02d15532f5c523c20f2085027e60784b3013d120e00184830a6a306a2f6c1470182028a241c003182e013c29384830a822d642f68c13148e300c39787470d7a1b443c78ac5004e01341088061080e411a523c54116b2144c2938ac5004e08445238bd70c6a0a4c57483bf0a123b6a523c43d08ae303c4ae8b288eef00dc60045ed8006305c027848309d218cc22484810ee61ddc35e87630eb61cbc27a8c03181e000c60b83d3180e0f8457b826d096a144479d83ef1552144c27584e50b56170c2e9840f0d4603042378b948907305c27584e90906304c3198449090217b43bb4483982e13ac27384e90906303c2eb843d08362ac43b244838906291a091c1230e5d291e2758b1308c6300c39788ad8e8217b63ad88f489932c4c50284891489120e2898c170a2213ac273845716523e3c4ae8c030e5e1d043ad874d0816120c6038fa716e60ee457b806f09922eb2241c0c101ea2bdc209c0c7158903d603b80370141000e02784830006149c2a080f507ba2db401a84130ca617b4637465389d2113431988ad06dd17b629380350d96318c289895d168211641b7873b0df22ab45f54413806a30c42a6872f0d7a194c1078bea81eb150429384130e621af439780f488272adc1b4845316d903d62a080f516ba30c42f68bda81eb149c5688541159a104c07a8a47006a1b2c5878b06948f291c5b384f51e920da2587c4e7006a2adc5dd86cb0e6e0304631878708a62d2a209c4e716d631bc5858ab71776114c39b80c10f0e2d2a07ac4130a4e2b442a0851309d603d4231879d0e761ccc37c8759081603045878b95a0b63e0a587cae5161e2c7614e8946962713a45204acd8a4e2b442a084eb005e1b2c1b687330eb2102c0638acd01ea2d9c63185ed17c92b365b58c6f0bda2fa207ac46309d229042298ad68007120c02785130a4e03d400183df005e2b44365836d0e621af4776872f16e615045b38b5d16c22dac25684630851000e07a804f0a4e000c36580290a822ae2001c04f090603d456685130a22149c27584e70a822d9c8088b6107a22b445b58b1316ba1cbc3a086bd0e9a1cc41dc800306d92c4e274895d08c62c5c22c8a4095a313a4226863306d222b64568480959b150457240f58906013c5d28b9507a2149c01a86cb0a2216ac5668ad10146051c0b88b13006a11641b7873b0dc603d2568c527006a1b2c2898511160e2bfc54384ad003610ba566c5c30a4e00d4365851309d6030420787570ec21d6435e86f90e661cbc1b7844d08b22c3c58e8175159a09dc1288336959b14444a38ad115992c7629380350d96144458e894717e22b468088ad0963b09dc14c8b1d16492fc60608bf705322b3410889470dee1b3c61b4ba587be2e568028e2e96e713ac2738efe8907013c29a848296272cc48088b38961f2c1c5708afb12ba2c2a07ac459053a03d2241c52709ce2b6c5898c7707ba114c3ce84830e6e03040638787161e2d2e26c814701452c4e29380290d96319c2898add1f1e2d1422c88e695bb13ac2568c4707a21e743998ab18eb223d6802840891cf13ac27384e9143a296c53f8a850e6b0e2424483a68d9711041b78f4909eb139c27485d70835120e275840b0e6a0da20f7c5911759027e2eb8aa90a2e145427384e90846106c06980d7086e2ca4609803702e2007c04f8111023e1bd2027c04f174a2d2c27384e903de307c01983df07ba0f445898c7b1896165c8088c6b01ae110c20e86c50e6e0dbc2998fa116e507be5d28b4b03de14e45ca8b1309ea31ac80f848318e5140e35e838283df3ef456e8c7f174a2d2c2818c6b090631cc1cf81ef186a1d1c29f804d0da21cf42a3803b16e62c4c10880c71cd5120e274843909063b443b187728a0714fc27a8ecf162513d602783d507c2))) (q (ReplayFast.packedGroup 6 0x13c3ad838918da07723adc1bd01f63bf4344868b08f237240ee43b98d3e097c788869f009e139c35883b883bb13ac27381dd14b51a7e273869f14551c6e2268c1a8d3f139c54284e709d629b43bd8ced12da097c2748a8d134e271c001804f14a61c6c54e8407105e248405a83fd0d32166c23c83cd0d3e004439e88fb03d62e642268b868e371dec27584e714da15562dc8eb507ee01ec1c0c5970799097e27584e709d20e0438d825f151a29b4779855508c60fdc49085b904ad1d5e3ab8c0f08b22ce23abc4410eb5155612f871b09ce0e042748a8d09d629b4241877b1455120e1fb83f90d32067c23d425f8702010402785550eae097c241875f87ee0fe4349875d8332130212fc5550702097c3ae83f684bf1d5c12f8041009e0e8c1cf8c1b15b614bc2298add18ed1d763ab855504be1c6c001804f09d21d7454b85f309361a523aec365084a123c34687df0be61f823abc71b0eae28d23adc44516511d5e38d84e9144a013c12f85f30e36124c51944bb89d2289225cc4b909761a4c4c1455589d61c6c2748a67009e097c53b85f30aa917be0a18fd084bf097c38d8a8a85cb139c542425f8e36139c542871b09d6297400183810e361d5c12f83f706c21f54360425f8d261a6400183810e361d5c340867f0faa1f5c3468425097241fc26085ef098621fc0a1825f13ba0b9418888bc8eaf1c6c3a4c4e915011c6e63684970e351cd662383d118351ca6412840715051c6e24684e914361ca402785f30e351ca62748a268e3713a451446cb949e29442f98a40899313ac2748a5909d613a426441dd89d6139c0ee46c187ee3bbc23183930332194c260466196f60fda329c6610cca1492324c5b9172117ee2dc8eee8aab29d42478a168a4f2a542f98a96899329a42f98a6a89070e7c1d18adb1836319c014852f0d95104e41685f31055103e34c83ef08f50ee650e8a2f0be628b21c0c597000616b2171c5550c3e14920eeca6f0be629c20dbc463095a2a1c28f8428813f08ec4df4041809e14a400181b70082027c39e8547116240ac0108ae516162b84557829d042218cc22886c100c6002c806409f836e151c0db902b0aca06dc020809f05c60214001804f0e7a3ef4008838107aa0ee420780c7011e2b5455a8ab903ba1e2437c877c881f13a4207838915021e7c412440f89d6297440e8cd1165631043198a6087730f5400883b7018e0ee46688c4108a22cc21dcc08509d20e241dc840b9e9a20a21dcc79f09d220b427485f318da20aa1dbcad508a22ad21c0c04f0d02139c0c084e9070229345208a4b1e9e0bdc4f784dd10ea294418e8fde870313ac1c48a3b147228fc2f98a3d0d620ee217bcb4108a231ba171c04f09d613a41f08fbd03de29145208daf147107be22484571679048e2cb8524813f01042b28003075a0dca020c003009e010439e85471f7a22c48158021073e048c171844508ae027a091cae1155e2bec57281231639027e7de839f00061cf4008902b1162151c02784eb013e07bc55c8b5d018e1cbc205875b0e8107be2a3902b00061cf40108fbd073e0b8c02784eb05ee1cbc0f78b1d018e1bdc3af840a85ef13ac45642e389d22ad458b8b2d0422031c5a8409f876e103c1ea872f0e8e1d0437c875b013e2d0459c838116610106001804f05c61cf40088021007600fc02084c91f7a0e7c17b84f5076e1cbc3a387410da21be43ad840f013e2b8455a80c7009a3c5a04fc4eb163a1e24557808f013d103e5728b6716da0f541c08b60876f30c457d8c2907aa0e0461142f78eda1d9437c873f0e5e07bc5968b1d16b90b8e001873d009e00ec01f804105c613241f08ae5155e2c743778fbd0d7a0e7c3978afa85c72b841f084c883df0dcc1cf8ac8836f07bc0db4283805e2dcc3a4836c83df013c00181ef07be0f741e8840f20d6310c2d6859905c60bdc1418bf685ef13ac324895085c714a43ab875d0eb21af43b187790e661cbc17184f503ba0dbc01983b685c7113422c8441076d0a0e5d8851f0a52104c61e8283089a11646208b3102e23e1424684e2850714a45d88413187a0a0c171865306de310439886bd085a1cbc2318c2285c700d40198b610e522cc2141c2ff176214a45e182f70bb20a0c1718483188218cc0ee85fb0eea1e82241c4e913ba275424489da8827110436584f5006a00cc3b68b6116621c6c3948ee51785103e8358afe8813172c35143b78a3e165c61e8c231882257459841ef809e14a4568800309d6139c2d685ab0b0e147c2cb85c308121d5c3ac86bd1dda1ccc39783b71e0e0da46118c41166211044ae8c3c836f07bc0db8af70006103c3ab8eed0a4e2dcc241440f8006104c275840f0816170c1ea85a90b2e301a0dbc003036e1cd42d6474b89d6139c0378591070d1cd627584e70b0e16542cb8599180e2eb403783870e961cfc3ac872f18061cd43b08c068ef713ac27384e9151a0e24536476189d616ac2e18409081e0f4c0608c1712a22fcc7cd87610712252c53b830f13b11d8627489e112aa0c3c54b41b78aca000c02784eb09ce13a42d685870b2a165c2cc8c07175a01bc1c3874b0eb21d840db8bf50b56239c5a98cd5152217cc547476189d61cd605186498182027a0f7c1ef0c923e8457b4649800619242938a0a8c9313ac27385ad0b2a164c2cb8c0707aa280c50483fb17ea) (q (ReplayFast.packedGroup 6 0x124471289a7146e271c5cc81eb11f50e9e2a1853709220e9a1c9c01d03223012070c01d03223014070801d0676186c0d284e500061844810438d941620642038a3087071a44237869e867706940cf84e50d460cec1b083930712000c3e6853d0ca50cee23d84b507ed038600e819f0d320fd423c84930d3200740cf83f508f640a4001401d803a000c07083c105ef14f42d640e181c23bba0d0c54306e5007600e8491003a139c0d041dd8b7e0e4c1fe41a1891a28aa00ec00303ba007434c81a104bf17847b441a18d322e2c001825f0a7a1a3200ec1dd0006139477783fd03420e4c00e425f89ce3c443ee401d86c6000c29e85970039048e1b1853d0245077600184e501c23bbc1fe836307820e241c9804f034214943e684f9095a0ee481041a18c2217842ee81a108ed0386001853d0c91013e29e800381c2097c0018f1080830e841b9400381c2097c27d825f03ba038400186b51e9e010434184eb0302137402789f314c6297c17b8876809f13ac02780e10d62000c35a838304be3d3c020833b13f629f4478868303020b7c356433b89d6013c07086b10006077435a838309ba097c7a7804106750e0e53d85f314f10cee34184eb030217cc4fc887d05ef0c7460a41ef8d161a246e541538a3614741c9861e8007000c07086b51e6a013c001804104be07740a9868b01c21ac435a81ef07ee0e241c983730af61cd450241ef83de0fdc1c4839306e615ec25d415381c2000c27584e902a60bdc34586b10d6a29a454c8a4f080e0cec41542f784be3c44070415381c2077412f8003009e13ac27482f7070617cc0a98efd032229ac0f78eee82a7013c1c185f305ee03840ee825f000613ac27486b514d629440a983fb03df07bc226438389d613a452c80e105ee097c00184e914823c4435a8a83080e209419dcf3507f50bde31580e104be013c274868b1f7e1b2c26485b90e52054e31585f30826101c54d40e183ba097c02784e907de054c17b833b089a0e0c1c480e11dde149c1afc68b0d321932070c4e902a60fbc1c183890676013c07089a50bf22a5a070c3b702a602e427483ef07060e243ec835f06ca0e340708107003d0ede12f8fc287070d7c1b28153009e097c0ee82f7067611341f7800309d20fdc1fc8699033e1f143ec8a970d1a17cc2fc8695171226921afc04f04be077417b833b089a054c3af804f04be077417b833b089a054c25c84c30eae03b41f7800309d20d841c4838b0fb2194c34f907f11060e0c54b433b82a60fbc274833b06bd0e0e27487d9030217bc77789e10d321a345c189b286bf0d7c0a9825f09d20eda1afc15303ba097c00184e906ca0f140a983ef09d20cea17bc15307de077412f800309d20bdc1c1833b06be13a41e2ca81084a1f5430f438389d2097c0a983ef05ee0e0c1d083b788e62a021c1c4e9075a0cee1c48a8085ef0bdc027800304be07740a981ef06be0fbc0208383076e0e841fb892107f21a6419d819f0f8a054c2dc84e91526101c52643b798e211445a2438383de038427483831f062a5c2f285f30d2a193c32683a10d160fda1c1c3890e461a641fb433b89d21f244148389084a187a17bc04f0006097c19d838283df1cf401f81ef05ee12b41c1c38308a2111462f4383967a10dc59c415387de1d6c38d83ef0e420e8427580030082097c0ee84e914ce1f443e983c514ba013c3298475084a14940a98c2d15aa310402683830e821d343a58599176d054e275804f04be0fbc52e872108921d841db815315ad1d86275800304be1c6c52e804f08a211243b0833b05ed1d86275800309d2013c12f83ef0e360f1439083a11d9e054c5708b2d16620f545b9804d1dd20e0a0a9c4eb02a51c86275804104be1c6c52e804f18e211448158b4488eb13040cb8475074231c421b8c66878b13ac1e28a5c827f04fc00f43c58e3613ac3e987d109d2299c1f781dd04be0104001804f0e4231c41d6843707220e3c1e28c668e43000c38d84eb0fa61f442748a6707de077412f804f0e421d6c5a783c48eb713a42758e2514cd1c861f7871b074213ac2748a6704be41e21e2c427084a12b429283c5003e00fc0f782f68e3713ac0ee825f009e297438d844d8e4211342248437182e12b46074721982611042298c5f095a31ba38dc25f024e13ac3e983ef04be0ea41d785570fa2000c0ee804f0ca61c6c0a084bf02a729dc26180ed09d629742748a67030a06042f985f914ea267c2bc8a73020a21ec79f89f7063a054a38dc4eb0fa60fbc12f83a90fa213a453381dd0e42109c027839114ba007c53b85f90e351c86275804f0006097c0ee83ef075e0ea42ab84e914ce0e4452e87d10fa6194c3ab84c1032e050409f8477003e186c53a85f70e37041c4cf44bb8e3631c21f7c4eb142e077412f8003009e13941f78365097610943e68a1f0d1a187c23783930ca614941e08eef034a02d435188190e4228c42038a0a8e431abc51a85f31465187e34683f707fa0f040cf87210a490fbe2748a2503ba097c239861f0d321a4c1f7900308ed187e08a825f08e60e4c1b081dd000611dc348861f0d3e3bbc1e087cd0a491a7e0cc83f1098111ce23a8473033e1a641fe44ff837a13fa1dcc0fb0c362e6a00ec01d0a49077627384e903ba2a4434f84e909ce07741dc804f1e4e1ac454785f314fd077612f869f0772) (ReplayFast.packedGroup 6 0x3540038b09188a0d6c0a0853100ea077412f8bcb01ba1c4c25282650a92052c1708431173d037614e80310a621bbc0ed8261049603745cf42618a620a7401886ef03b6097c0d1869b0a32092c5cf823b059207e212fc075053a00c45848c4506b6050429881c305d2088c10e85870a3208ec5cf814b0a1a1bbc0ed824b84062b620a5c4f109e6052c2a88b1518660e841ca41dd80ea001c60c81dd077a2f2a0eec0a518fa03540a08459053a00c4298843305c209945c6871883272bbc63240a5800e1664052813f16290556298884f0bf902965a18565008e2c3403a803702de0292003cc7d0a622ffc1158299161a01d436185991a0608cc5cf813f162a052c1028bed0c6a001c574413f8a6a17442d340d581ae035409f41418bb2175c09fcbcb15fa3192099c0d7088a175c21040fb81f636542208d9281f711642218e5081db14fc79a4067937e02fc1cc404f898a04ca00ec77f0edd000e0278003091a13a4275801d009e000c24b8a128007013c00e84eb09ce13a40018a65142a06f407d8b530495000e001853d009e05047a7801d00061a0427581810cfe13a403380ed13ea04fc43c414189ba1faa09fca6b14b217c4269831d18da181c534826904c20b544e040ed8006177412f4067809e000c0de80fb0c05013e00e800309d6139c2748a6d14ce1f443e9806703ba0e4407683a3022a050423b85dd0c361824027813f020e3d9a027c4eb003a000c02781dd09d2299c033838f01da0e8c08a814108ee17743e887d309ce29b432981230981050627484eb003a299c001804f03ba019c1c787d30fa21784292860309d213ac00e8a670006013c0ee8067071e03b42738a6d0fa61f4432984e5014e064c2c9863a81db13ac00e8a5d03ba13a45338141091e186c02784e714da1f4c3e88067071e194c1c8815510f6000c2f88681030a060433f8f69084e0c2c07683af007e04fc08582a9055e29dc79f83628617050427484eb003a299c0ee848f024d0506001902903ba13a4275801d14ce12440018f690bba408209fc141027d0776275801d142d019e275801d142e007427584e914ce000c03385dd1345019e00e84eb09d2299c248801d09d6013c2748a6700060454033860282ab055402785ac82ab007427581dd0616285c0aa8a770986013c00185f10d061a0433f851f0c06182c70589f7075e15942bc8a730cde1e6c2e2430b89d6007402784e914ce000c2d6851f0926180a0eec01d09d6139c536804f09d2299c00181a10e7a00440ee848f0c06147c2ef85e1079641fa0eec01d09d6000c77084e914ce04547874155800613ac00e84e714da013c0aa813b0fa61f4481c81dc85cb0aa430541ef8f0a13620eec653024612fa0a9c9790ce50076001853d067600743448361171607bc18582e503ba1a2c0a9834b0f9a14941e08eef016a0e321a5c01d03ba0d2c00143638cbe0be442f4361809e13a418587d90fb60b940ee801d0d16000c526834b1526101c4148a25016a3f121a5c6af0c050cee001801d0c860774810430b803a1ad4358824a85cb000c29e82e50c560774301800285cb0074185868909ce0b94636872314590c2e27384e9151a1ac454742e5803a1a2c00184e7153e190c6e78a2a84c319cc7ee834a83bb0074001851f0ba62b7a0d2c39f03410076001801d06160e4c0d285e103ba120c1c48a1e83bb000c0d285e107260c2c00e81dd022a103a0eec5e309ca18441a180eb154609844e141a587260c2c00e82e506c206943ea804f0d1a1b041e085250c460cec0ee41a587260c2c00e8003034a150c29b8961143d06961c982e506c20c2c00e84e50faa06921b0c36506c60d8433041a58d1a054c30f86530a4a0f0477781a507061a8a172c30b003a0b921d3c5170b590e4e185801d0e910c2e1c9801d09d23c9c50d4261857a2a92125d037000505562ef85e10979007600e862b00060386810851f05ed007600e80030be21a040c281810cfe13a4070830b110605544d280f104960bfc32f8a9684970384274801d0616220c0aa89a501e21a542738a8d000613941258aa7164a1e641308d87074e037c0dc8ecd10522b0c0638af284c3139c2748a8d138a3b5c5de826113c20ede0a1866905f10e9e30e8d870226178c20c81430bde3cac1f981a884970c8c54b415581c213a400e830b11062a5c269815504960c744ff834d83760d52125c01d01c213a41858883152e134c0aa84e317f905562748003152e17c434081850cfe0bfc33987b90f661eec373871d0e5a06b44ff832712aa27840aa8fbb1052092c4b5430b81c200742748695000617c434081810cfe2a5c1858e0b13fe0e9c33887bb0e5a0d32185c0e1003a13a400184e7151a1a5454b813b134a0edc185804f0c150c2e27485e30bbe361c17c89c513c20c2c1308bbc876f000c027860b0bbe13a4070801d0d2a000c27284e7151a1f6c3ec83b7009e182c2f18d87138a269483f84bd149a0f040ba8f2907722a4c2dc86111e561eb455143b989d2101c20543b7957a000a1d3c4e9152e0c6c4aa40e19e4e00742748c6d144d0076273801d0322067c07083a7076e3bf4244848b14590ede2738a9f1456186c24787c4874f038400e819f0006139c315839314560e241d383b708fa1f142ee8602876f139c00e80e1072628ac1c480bf12da06940c8819909ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3162291c00318a914860018b928a2f000c5f0451580062d92286c003160513ee0018c3889f3000c62744f38006316a278c003184d13960018c52816f107c06a80b689bb02445af44c984222e3a263c523027d02d605a8eee8983000c5d944bf80062f1a25ec00317f112ee3a68b74831f063c1aa44b984ae0d3635b834c84fb376c6f2827d1afd12d62108cc11909007630a801c894b33cc6a844a1883e06e40818fc71f32026406842f98cf219ec33b418d8d221a24193818d05f1123e2e08be2891708bc383871e8913118c3b342f585f20bd42d084c6890718f432186a288f705c403b8fca88f3107c33186670ae511de29a85a488eb1acc357825888e70ca40da43398bee0b6c19c441584ce3f3a027c61305aa18e200ec415003a013a230ccc319ad105620a846088bf0cac4cd40c98152032222dc0ab04d504c618e8130889b37ac71982271a9106760ce86a2889314cc3794437855e0cda163c61d058d10c61458b46858b13a427384228387070c016806d1fd5072613382c7058a1a440e444278a660762212c4a11741108665c8211196506360c68354883f145429085ac834716e41fb41198c3a0d0c16482c70346046465086a2882f3f5c68f81788827223c44d88990d422222207c1b11f510cd619a82f31eb5102e47288ed1156264441c43fb8b26165435143f586321fb21f7c79100890f3e1ef802f06d90f2e0f2864e879301b404a43c58cb60aca1dcc40311dd0e9e297852b1d1d0e5e74083df1a8d0e4e68b83df1bc90e46017852b0a9e2c421c6c533072d0e0e2dc8be686cb02d42fd4363822a186c249847685af0b5c4b9427f82262cca006c5d904fe00321b0c1bb1de10d7633382fc86b32884400434b8b3e12c41e640818102168c110433b8bd210ba185c6bd20f50b962f082e1895a10ba165c2770d090af630e87c084cb1acc1a642638a22147c305426184220b2a12fc97b130a0c0c48a424b88a62b4a118c5eb04e907862eb80d71f2907761208f3c83b711c41ce40db81b6042c08e8f9e8393065c17c41318d4e04c42669000838b1c1438641a7a06a3b9a0cac0910461064e0fc81f70a322bd20bfc21d00f22f620a6cc99194d052e4cb8a49133903e607c8df71bf103e61ea83df1be9037631a8d6281ab148c1d340c3818634f46a183d11a81030e0618e6907aa399a061c3df17f502962958ca8810f0ecc25540498a3214442be40478c3a0b22022c54f0ad500f63228f78801b153c15e82090ada1e3c76e8713038a002c131400795b2021c0228c19007a001c5b7800d0d7e00940238b1518ae082c79880490a22052c1e78c44810f003458a80451832030c550873b0da2001c5b786bf004a011c0314045800e151c5b7403d800e2dbc2a38c57161a031c0ca81a701a206740038b6f001a2afc0bc86bf004a011c06a8b1509e213cc60c8357018614ac55089290e621cec10586d7173e029405d83ab0f8e1f9c04386ba801b315c0038b6f0a7605fc60c80c3001a2c340178ad9018e037439d86e30dae029477181e1007a09dc0228b4301aa053404380f881bb05fc60c800d161a00bc061800716de14ec3ce836b0a5e011463e8cad1fe60372061cc5707be030c586417f800e3a1c5b7414d808a09dc1ab80d5029a417c63e414d81aa09dc0038b6f054e0ab45e58bff0392053407c86dd0d76011c56c4045800e2dbc0228c7d056232b406ecb4308863192006c0071e662dba003c007183222c40064007801a001c0618c56800f2b64299800702fe08345f640c389de13cc1e883c9188900360068ad8814b02545c2806d17722c24622404588b211040c98b42801b00345598c44801b003463e8531161a13c427980a504062e7c05d8c33161a069c276819509e6011462b80d110450296023802d000e076437b86cf008a0182006c00d008f13c4279804b009a105a006cb0d001a2acc62283d518ad00365868047188a2c245dc806b018630642a18cad18ca0d7400680d501b202945a14047961a001c1ad806d0186306400680d5008d02965e585e305c9003601680070386003436980a4808f150c58681a7032a13cc5a18047007e0de41d08c5701a230cc06383eb1005030e01680070a661e7439d86d7014b0254022c0c718ad001e0e18007014a30641ab80350a662b640ed8c4503ba092c58680dd008e01b41ec80d50f3a3db4022804b018620845cf424b83ba1b0c0ed8c4515b2029460c8533006a08ec5cf8c570406012c1e88e9083bb076c6228ad9014a3064299803509e213cc5dc806f0b22315c1e881410f3a0fac39d8c330da202ec5cf824b20a5076e836800682970f441f5845f1e260d6206ec2271772166409f40a5800e22c420f8b0c800f31f40038bb9044a089c5ff8b0d014a09dc14e828716863c7c5e540a5977213bc1368c450b2201bc63e84f109e602945cf80bb01ba30ca0a0c3d118ea2ada06ecc5709de09b462283eb0a62074c4588c1907a231d42d740a5977213bc1368c450b220d6c62b8c7d028214c40e1824b014a306456c802703b61bbc2868549029502961e88cf0800f31f45848c45000e029406e8b0d00da166414e803101aa050429881c303461a6c0ee86ef03b6092c5cf87b50476340c174801708b507765848c4506b61c4c35d81dd0f6a2e7c0258ad883bb0b8417482651795037663e80a5053a) (q (ReplayFast.packedGroup 6 0x3962415c1cb1ebe17e464d482994ae3c92412c26705f9207e01a881e904706e43604411879e0f7c2084821806a153c40fc2050e91182629686088fdb00a43a247d38e9a04e44084609804e18223a2c20b0e891bee15087d28c1308443c941e18fda1822012c02503c10c3629982030df50c0e186830310b20c3c43641e38a1e078a40ece09042632fa40cc1f903ee143c5be42d780aa05f416f82d68bf306e42fc8f5e86070c0c18d8862861b0c64192830d13a1204640889eb061e2722408c31b0606275a18fc313063e0c8443647618b2a16b238ec7610e3a0a4c6de48038bd615ca400c5251f9d01f603e8b208fcf3e4c77887e68fdb00dc09347eb8f420cda3f3c5590d2917e608385f880e700dc03947a184ce0cca0bfc7a102fd1f961e88d668b4f0fec2d347d79c42192c30e81fe8b4316843eb47e18cd22cba3efc3fb0cd51f763088f608fb7001c1ce47d99e121d9a3ebc2f1043d1f562f48f828fa70bf4199447188e20fc40d446a38d661a8a3e8c00707351f3636081f68f97149432e47c98d220bb416442899bd6375c1448d7883fb19cc0fe47c788aa1ac23e2c6b108b221aa214c039163d04f609e82fd0cd210a23dac5190f6903960728f828f771eec3dec7bd08aa115c73847bd9cda116474647bb9dee3664310c4531b49149631286210a491ee623480ba8b3f167c32e47b58a3e18a23d9c65d05fa17ac31447ad85de01f421947a185de06a2332c191033e1994090447180b211c23cfc6351d31182e305864a8f37024404787e68f33047408f81a88f132d346a147859cb239741e88e5e801b18d4294800c8eff0fec2d6476f9c6e0f5471a43f587ea1dba396c72d1aa90f5e0f480eb0bd60b041fd8524826b278c1eb8e92822f07f409a811703511df634886870c951d363be874d10c91df618d831910e111b623685610586126c314477b8ef60c6c18c888087eb0c6c1fa477b93fa0c9443347718da2184a3b7c7e5064a20423b0c71d1afd1d7e41a8319063620fa3aec5c3208d163606b858c8eb706c43b447579cca0a746cb43d793c60f5a38acae30c661c5439943d79d3e0f5c74d40a1807602823a6c32513d51d262958b10880314ac20083ce8e8b012c2a7904c8e6b353c6a683eb1aa10a5614a8df28e5b18d46ab47298d320282391cd230c6a3492390c0cf019a06a238fc337166e0ada38ec291052a381238dc5310062329238cc59916c50f2601683c888f30d0423c865c8b0717442c147178e2e0a4413d8d908e2f367c1428e408e2b1e44280447188e22152389c07f07991c3e33d8bbe8e1b06447e947078686044c0d4466581fe041c05b43ff837202cc0d443c1878219943ae83fe831b099c193818c8dfb0c9c7ab46f38a662cea36ec0b704911b2e11d80808d83015c02981a8871b08441c646bf8f56046c21646858d0a056c0d4442587ae1092358c6b10d7e37042298dac8d7f10ec21e8db08d6330946e246ad80fa06a2351c61d0c950b5629a8d1484c714f483482630bba177c20485a6809314f42e8813f1a2a2e4431d804880ab22d4452817d05aa229a003c00700a9156e003855a81ef001c07b4409800e1022241c00709050fee00383fa8677001c19d440f800e103a06dc00701b51a860038efa82ff001c0bf4231800e08c234dc0070df904de00381368d33001c5ef45e9800e17a2308c0070c211a560038a368d1b001c5ad4685800e290a33ec0070e2919ee00387448cf3001c4d545eb800e17aa33bc0071f51171600385c481cb001c072409d800e0272339c0071f1518ee003863a8cbb001c35141a9800e06a20a9c12f0cba054a1ddc50707750dae82e836a87730ee43fd4671818e0f7c3df466f8ab2194a333c0270406207a330c52f0cc1198e2ab83a889db009c7d88f4700c5001e276894d000d018e013804b0406018a330c2891fe1196e2e881a68aff15642bf46538ba23b9a1b8c52b00660dc2277ce07154113b6276865309de294c52a84c5148916a628f85130b51194e559865307a60f5c6068ab30ca60f6c1e988b11609194e3298c0907ba30ea329cc3b07c222c45804587801e4162230c7170b0d063e2308e0d1a56089c6e6418d831a2f041648687031d10262e984088bff18042ff852483c30a540f04649853a363a321c2170e1e3eea31ec4c70f95015602c80548c73126c6df43ed826a05e21d9c0ab035e023c7ed83b3019619f41f686d88c4706c47c981768c3f02f400f46158362065c0bb85718132026c2d142e3937e3bcc1cc40f78b2e14fc2ab83a106f2003c008839b079a0b8c20f8f0501d90006000800b01ed01ce0398bc48adf1a64345864a894303f425045018ae214042b74613804a018a2adc55b16fd107e20f865285c7107c1714135883e04d2305c41f1c3104de20f81368ae7107c2b94609883e31222fec41f1961020e20f80828bf3107c5ce45e5883e1a322ecc41f0ee1175e20f8fc68b8b107c79745af883e1ef22d2c41f1d91045e20f81168b47107c76c401f883e007a292c41f0a49161e0758b7104122d522bec5cb0ba606760cd819c898f072c0e684c7193d137619284dc82331acc08c428387b20a0a2bdc52d148d109e01a842683b7157c0ed424b8a5e092a052c533014915462968aac8a9304447bd40418a7201022a1c003166914ee0018c0a8a6f000c56745278006) (ReplayFast.packedGroup 6 0x33747318e59041614ac70989bf1576396c02687bf1cb2397c3c28095205a34ea04ac3df005e14ac1e7873b0dae02545c2806d1c56020472e40b18ba202c45d7834a8163013c12785c3018202c44df83ab0a8e07d60fa83491be208346774349841e084c65b41f59cc6377c1088cdc8163327c2a380b10243048467782071c3d04861098209199502c67318e5919ba14ac3f6407787f60bda027c1f500aa0d9444c842104a201dc44481b90c7a013c445811301620482027c05504a2223c16d86ab06921c9c3d4804f0bee2252210c05508fa401c44b436580aa07d45d7889683eb174403b81f481630cdc19884a10162103a0fac421193e11840dc80550c7a0944127836510ea3bc40fa84a1066d10860dc81df1dbe30447f441bf994624c4169891e80ef174402a81bf00ee2242205cde71d12084467341bf837e094412781b902260484155886c80ef015403b8395912e125c8034077849e01dc2a381bf04a221b20dfc1bf0a8e093c02a8395037e151c127805503723f041b28896837f015403b8891049e102c0df836505563d7c7d08c10881701dc1a54365993e11840fb87cd001e217a03bc24f00aa0eac4df8fc106ca06e41558f5f18223cc42878076872b206464f889086cb327c44b434b80aa24f217ac5b50b6e17fc2b741b383d207e40c7c0eb0ce5061e3348408803b24fc491893b123224e400e8936826b13144ab405580aa3e846088f810022003c415412b9d5a3aa46ae40cf9c2a082c66f40cd837e0342043c4a1163101ce18f88530636215a02bd017109d015602b88b100ae3ef403980570b62021c29f82510b5a01542cc859505f60c0a043c1b3205605da02ac0570a7e16b42cc903b0ba2093c0398055031e2d3c79e405580aa0d0c2e980570a7e16b41fd862700e616642d885972076174404383ad019a3d8c43c88e8819b40ac58c849709c5021e0dc812a80af01541a185d1049e01cc128903b019a0d2c36180cf05ea015c64f811b11c2232c44e88d50d4e0d9455d902d11ae04d42d980870986236c0c3878111810d963e8839b072a2efc1b2813b04d9015e12789bf1e7a2aec02b870f177e40b40b18f63026a282a1a5c0cd04a2102c08a840b182216c4066903b00aa0d0c2e8824f00e623541a589bf1e7a2aec00b867b11ae334441b80910e690d2e46a85b10686046c0dc87071e9a1f4405785e719a20d2a205c5b1207601541a185d1049e327c4118f3c85eb1f4c4c9881104ce0bd21a5c40b01f1033602a83430ba20ebc1d58421019e03341a58ef0884340ec0dc84910255063e63c8c8118a208a4210405580aa063c7eb887c831f1744127903b03f2327c82a805500e6094406a85c3031e03342b888e111ba2ebc46c902111be26f42f98e64831f06e40fc8c9f01aa30447a680d1015e02c42f385f919a222dc465818f059a22a22b8c1b90e9a20442b88676881731e43b7873511ad0456470831b1195015608a90170d3a1744039825120aa11841c4863900aa4084818438997aa2ea41128b54869721643cc41158ba6174481d9055069614fc43d85ad0b2a0fec30d811486971744127903b03f2327c0dc80a720aa174c2e5807304a2035443183af075618a409583fb081203342d6853d07122f741b2807104da0d2c25b87210f32185415c875f0816015472f8e6107ba396230dc1b90c36126c1d688b10255207e69d8ddf044e38aa1c4c0590e1e2efc33b8388831f030c0c788550bfa153c40f8d171ba208a46ef487990f21dbc6a88d4f07a6354a3b7c2270edd21e668c8ded07c237ba43bc53d10c9213e5ab8af1044e2eaa335c409047312c433540ad815a08e207cc0f9109e346a34bc3d11ad101ce1288073175e06e443c903b0ba2093c361887f09361a5c43b487f9eca3dac37d81268d2f066c34b88b490f321e443ecc1110f521e60398baf037240ec2e8824f10c63d0443bc8751159218e24d83ae8fb709c455546f58ec2120a095c5b11e8204ac3ed457d87c20f4c1ee8d58871304ec7ac42f3866e1054199407384a201cc06a81b905e621f406a807305e6044c1a1872085e7044c0dc887e80e740ec06a81b90ba201cc17983890d2e1d8429f83ab10f22f741b2826d096e19a437a857106650e262e8903b20aa01cc17981b910ee045443186f515760e24314857c90ef066c45a48639162174c43b42f383723044068812b016221ec5ee4073914a40ec03986910d0e1a4c34b824f03f2218c0b082f290c703543908571117a218c7b148bd8ba222b664f88dc80e7229445680731f2522b645288ad116b405c37d900e915b229482a903b0e42045608a86290811229606a81b9182221fe06880af016221fc0dc80d1016230442508f8890ff03542fc833690fb01cc77844cb899623a243dd02b1ebd21de1d581b910ee21e6007885f000d21de1d5855b17b9132e47d84cb107521d679e800f10be1b02438cb770bce005c1ce486da0760d0c64f8f3d001e005c02b885f0bce19ec412c33706661f2441248658c22180a431c3331e561382179c2f30665217e59185b090b301cc2d848559c62351c1138de8909f03e466c483589621022417cd091cfe0f7c6a245fd9c5a34f41138de085af0d040d441cb916a0b5a03bc03903960aac09085fd105e01dc1b246fb82de1bec19b482f80b204541ce482d8a5a1d123f6ce130fda))) (q (ReplayFast.packedGroup 6 0xfc7a780d51eca049c04e8f110d0e1bea10fc03f1eae159c27f825c83c3095443b40ab81561d5201fc9cf007e049c81585f6837322ec47f82d1115d04a61578606813b0c7c093809d00ea06e40f040b5849a195435b84730b42087c5da837e813b073c01b8075108a168c04e409b91be22dc16888a8807f026c01f81271eca0aac12980b50c9e3dac0f28c9f047604a421b81f505f6216a094c1271daa06c4082812913422cca155c09b04aa049c7b281bb1e5a1acc05a864f1ed6079433e8c9e816b00fc5cb409b824e0ed405a832f04a60aac11d803f1eca026c0898ed5104a24f43a681f4813700fc49e8f6504aa0cbc155809b05ba3d940938255007e02d4197825305560904205838f047626dc1af832310aa10dc226863310610b767b28255007e02d4197825305560904205838f0146026e00e9035013505de0bb89e905ba25f21c7c75b13710aae05a803f024e327c64d82a5020a0aac3d5893d137a1d344e6432f816a049c0dd8f2d025204442fc832f206a2cca197cf3f016a00fc4dc85b4816b00fc2c1405985420cba01fc0b500b209547b2803f0136158c1d6403f807e094c05a824300b209742e9838e86bf17fc64440b580b21792043c177010e242a059c91b05a624b202cc0590ab23d9412a809b007e15bc3378059807e02cc2a48058816700fc05a857904ba094c05985770bcd02d601f812704a6095405a85390ba209742a98f7b037202cc60885c50b7902d6331865280b3174412e403f8b12049c01f83cb095100fe09381bb0252016401f85890aee15e42638f371a1622c404140598b1215dc0dd812902223cb47118579098e1acc0cf82550092342c1af864d049211dc30b82570b2e02d402c83a88bff351c1088d168b13196c2c484a99e5a12a22fcc6b7049a0d540fb8b1b193d17de1d788dc8bcf342c5c882488b83024404787e28b6b31742f385b5199902fe2e080be8bcf08241038d068b6b084c1038e268afb031c3fa440b88162074107857c871f03541d783ad0a7e26fc1c780bb20d63bca05fc0bf04910c1604782e78b6a08766438213040e34ba0c9c21705cd063611d819304a6063410f830504390e3e1d6838f13760f5c78440cf819e39ba0c9c23b032517962c48c9e8b9319742ad8628828b005c0a286c08067002c01945bd84a60974059824880bf00a402f45b79b4e39bc74786611c8516d66a38c89041634a2191c1f510aa0c8c1088d17045237421a5c34b017516ce12689be8b633a0467182111bc9167e12783368b13151c1d7457d841a341a05ac5e5016912a62548c9e8ae305743604255867e0952250c6b30d5e09721a2c7571bbd05f60be882f1cd10c8e65a8cdd04563222183c5e507ed09561a2825384aa094a170c2e1060e272c4fe42e193be0c1a095c12b06460b84250456f8af209722b3c01d0b55095600e8254863b0f7c34b43158ef6254c496831d10950b861f18d0482db05b40b281a8849f05ac0b081a881c7038c127416382c61ac422b831485af2a1c28f82e084df2f242f180e781ce038c16b826e8abf166c2cf44c5895a10aa250cd5b07b63a9a210ceaf08423aea23fc68d03f911e6192831913090d0e1a1861d07f50ffe1ff808083d707ac495446186861f2a210c3d91add0ffe67686c687830ae43d082b686ff1ed432e430790ba2204183886685670ae41bf82b287671abc23c4025888a00921cbc40307650ce623f8338863f06447a24137836204da057c31f015d0e562af8eea8727165c2b34195864a0652173c4d505cd0dae2de83c086b7044c5f741db806a3ec202cc05903b5063e0f4818e83870d6c0e1431186221832173c31105cd0d96105858886973bcc4df4299872e39ba14bc297053236a2019c03306d50d2638e900a864704ac75c8d6d07b23ab2095c57d02550c5e18b832305b605dc4754323919a0b744f84317915605dc4bf4315887e1f1c75943058a32005c79e42df8d5e07442e4880284a30e4c6f0417d905e05f41f08d3c849f039c0d441e38d5e192a0bec82f1cd9055e7ff815682c721ac3e28eb10d6104ae0958ea90fc9042618b889a81a32454068890a81630c0448440af816202ba04dc27f03721b041ff8f3c81330264497409583f2078c0fb408785ba05dc49840558d823cf2027c13b0629007e25784de803b0154128801d111e013c44d81b905fe18f418b831d060e2224419888d020a0d0409c86150211007602a801d04a2025480384971255007602a863d009e0bfc04a8f63200e007400f849703d5007e1a1808702c616c200ec095200e125c02780550136025402a804f200e125c0f58095200e123423e84970d6a3d8c0dc804f05fe015431e8ac7003e0d0400e4087822619ec3908086812b094402a8095125d02be42383231265025602780550132013c02a8095015d05de16c82df02f902560dc804f05fe015431e824f020a18544828959012a0c1c492813902131c847d74101860a4192068c31d108102be4ac83171221026e49f8317121902665b48958803f026460885b101a205dc33d80af0202042400f40998132026c0b185a30e410c560cd819d02721f7a0f5c93f063a2122058c317062a214204ac34301d607ac48e404f809e0154448804f00aa0e52027c5d1037202c4027805504a207d404a81bf076a3bc204ac04f03ea151c12780550182) (q (ReplayFast.packedGroup 6 0x41568099024101662e8840b05ce003401f849b003a382c1654001801a174401f84990936000446e8c9f0b96016412940018ba20034357833f04ca172c01f84930936026c0528c9f05ce01dc1da8f810a8a09dc14f801300010296006801d007e126c04d85d10b861fd444880a5011e0e3a04dc5d1001a31b420588dc80af17341d9400d801a17442e18057016a041407e8c9b0c0e327c053898b11c22364067809b02ee1eac3e086b708e6171a067ce711d1e38747468deb099e2082053c5d1001a02d40828c9b007e327c7e080cf207606fc0d880a70206041406a833f069a036c0ae83ab000e156c1ce40cf816a17440068105193600fc08e8c9f020603f402b81b10952181c00e8f1d163e1ca432a8389082502d602b80b5001a06c43728c2e816b403c00681b11f261c343b48f89021e015c0bc90551f063f042e8840b01be3d842e04083926e279c5028815144602ac5084057801a174404180cf020a05cc64d81710c0e327c01f84130212015c05a8252819f020c00681b11de2033c4de800d1f12044480781b10e1a3bc42e88fc10756415481d84df072a2f7441a85fa819f00347c4810f201e06c47c9870d0ed2020c08a9055019e181c08584ff1316152450240cfa01e00340d88f930e1a1da408a90551de240ec3148f89021e05947d78275185e408435a80cf056d059600681751f420aca08ac00d03623bc47c4900f010617447e083ab01be042c311833120aa137c1ca8186821700342e885c302ea077c19740df801a3e24088900f03623e4c38687690ba20eac1c1810f1de2415481083950ba61624067c5410efd02d607e810302be02dc3cc4083801a06c406a833f069a1adc667847302e605d40b2870d1f120d843b480b51ea2010c041859720aa40ec314866a819b352c6a883dd1aa502966a38d3d191234a429580290096153c16e40779ea2327a02cc5411ea216b42cc856e801b00342e585c50ba2007482a8077014a3f040de82cb2042087412989bd02ee045446f87ab1de215bc02c872c814b00342e58255007e094c0528337066615bc3d687a5047a0ba43cc853d0a820ada052c00d04a601dc81d85cb0b8a174400e80a5019a23a446e811b0756138c35f8f43025609242ba8fc91ee1033664f81210a8210dc0e440a5917203341828121198901de82a85c50ba200742e180771f820b2c81082e70722351c6a482510a520f2a03bc00d0ba2094c11985c300ee1eac04c87eb06c901de82a85d30b9617142e8801d04aa00fc06782e0801b174c2e285d1003a02940068fc11f5a0b2c261821d0fea237c470883711aa224446c86a5035617cc40784dd118203c437e88a8801b029482a834d0b8a174400e800d0f561f041b080df05420bac58d84e3193e06e408589af0022132c1c08c911aba35d4696812b09dd003601f9055067e174c2e585c50ba2007406782a5069a172c01f80a5003a17442e285d3067e415406788dd09220eac81d862900ee06ec1268429001a138c38680e50b81033e64f82e70a820b2c3b083ab09221722052c24d069a0cfc2e985cb0b8a17442e180cf0f560d8438c8b1b0542327c14c85fd0fba11dc42a80a507960942067d03b20aa0cfc2e285d1003a170c0678ac11f8218a4165840905ce16d41c840cf8b8a174406782e189c612a2067c34d193e3d442a284c681330c9404c400198c2033c2db83a700020f3a152c01d0373225c3fd808b107500360dc83270542225c00683b9118900366988d371a4e003469a40018e761b8c3ea852b040e000464e886119c90006295820b0ce200046c141c991720c5c15287ab0d7e072427182e10c0a058a182c75f060a0fd2192c5d714020c9443445d786360c6444345c5803a028a2e0c16311e516f612a879885b7223c44c82db111100f62ab803c8b6b05f406184b109c1162615c82b7065608c219cc9e5140a204c5068a070672261a2c1c33305421f8203cc0790d5915de129856f8cca09222adc0b90bad154e08e86991f950d6606f869a81031f8404085ee85970d6444240258c6a14a401242518186165c17b85490b5a0b2c2a0825115960efa2a4ce831a920f7c7384115822a22420f5c74d03d50d663cd8358840f053464582071b0913fe7c1814c865f327c129810904660d92084c32f1112042444744c785fe007427184a902fa327c1738b1b0f7602444a143b7876e137a254c17d08ed11f62e0883901161fda1d4c7bd1b3218846d443918752351a1c7c391071d0a6664f85c308ee0a64128852d07962b2c0ec4477803a170c1c783910fed10de2d6859709c604aa205cfa1193d0e462058391075110a62e985a10ab621c21c8c0c719be0e4466443a9991234f401483a91a51102e67480c71a8d0f2e37b86f10e721e442b5854f1c2a385c1e78d28878f01ec0d443a98a9e0ea21dcc217113d0ea66a387491a790d967318e590a560d92197c32f11a60c4c459438f98c23a047348e170722350a1bfcf9b0f020f1a1b2ce6319ba0d94709432f86420c6c4534323885200e436e431f877223a217dc47d007d0b767be856a854b22e418b82a50f550aae675829d193905de0bb88cb11520b6c46f41bf91fe233c16d88ae828b00640a240cd837e331a048c0cd0122023c3f440cd90e6022c40d403f807e027604e831f1e9e13fc066825c843f063c02a409d843e) (ReplayFast.packedGroup 6 0x19629e86f480c70b6c4c3405d8ece33b40714051842201a42a8402b8a5a005412b80c1189a09ec2268599105100560158ddd002a395c02e8e11040a153c66d852d00c6199c36486d11dba1e544da856d05a2391200ac567002901061ef80c70619005600a804120563922020ccdb00ba3844025802b1bba080c00a85331d2a393c1ee83d107be3954726847b1a71005666d80151b2a010472680511c9214e480c873d074a00440098e53089610e472a82d71ca1014602e8e11009600ac6ee82031b2a393c07d84551d3a39541ef84ad04da34e2020c05d1c22012c0158ddd0406393c0208e4907a23a72020c05d1c22012c0158ddd0406365472780411c9618b43b88746802b3654727805d1c2200ac6ee8051002a393466d82030096024c724853907420ddc69c80c707aa01941138f191c5100560288bd119b6024c724853907420de400a80f681270174708802b09da3772032c0310f1a0f22028c5d100ca39240498e4b19b6393c02e8e1100a2365430986c90d7a18b40768e4c81270174708802b1bba080c66d4065805637746ca803100ba3844299836f0e761be472282010a15017602e8e570ab201941218bd1007e194c35085d105a90176032823b1c5200ac6ee8cdb0422046401f8e4500ba089c69c80330126365415b829101b6051c19b87af115d024e5e8816f00bf047c049405d80ca08ec714802b1bba336c1088119007e3914296823317a62f3c25386ef0dee1bc438087390f221e2c726889100ba222415b87771a72017c10c85070b1e162c0eb856b0d5218bc06885851c960f3c0e3405d99b6019411d8e29046600ac6ee84a70dde1c043c58e4d0de21e4437b86cf1c8a08442968bd3179e0a446ca87771a72017c10c85070b1e162c2b6856b0d5218bc02e8584823300ac6ee8e47056a0a04112888881a314b4108804d03fd019666d80651cae00ac6ee89bf1c96034425382610de2030408c40d184a6034469c802b1bba2f441158227031a391c71482ef05e20d441a9821e82331e4408c41c7873e39220c6c02b1bba089c7f18e288233019472b802b1bba084429689bf1c961d7412b40d181a203be2b384b904a5036e0158ddd006214b4108894701e60a5c37b40d19c8a019472b802b1bba336c2968bd1137e094c01f8e4b06a201345738d9502de024e2b3855280d7159c12b40658ab207e42e8865305aa0464129405f80da01ac02f8e4c805700ac7a8405f8d9638a2015c02b1f4234e2019c56712a100ae13b8e45031a38a417382291c8e0d3c66d802b0ba20b847278e5704260194368873b0a8e39241ef8aa08057336c0158b1b00d6071c04285410a8e39241ab8f351c9e036c063803301f6113c72980d100be1b2436686bb0da603bc04940d1809a012c7258e1108c60d2a019c03301a10b9e2d5801d1c8a174466d8e5705c2084c3f7418d8a8206342a380011a150b860638e4e85bb000412d401981aa004c00c905b07d90b6e4c4897d10120e5c4c642d98dba095a152c2a5035102360468942859f089c71842b3811635c2111c56704b90886424884d092e00fa04bc02f012e3fb20ecc02d03b107fe0138842839f073c2d18223044202dc20741678476063478540e38dbe038c0ff416582ca059a152c46701c903ae4b189328187143c075407b80f6030a0cecd9b1cf2111473a407f80fe0a940ce42ad9492256c48a41e9842e0c420d3c1a70a6a18fc32385a681d707a40758ef11f261a52152c4b7079902be16c82cf122d0166057805881a300a47e6805e80b30164068427d8e2e09f2039c52b06d1016623c8072806f028c01b80588537100c4cf40f9878a0ae205ac0c301f20a6c107831d01690a7e2d8829f1a02083c65e429f84260834701429b818603e4107842085330eac4df8000852f1b3c83e41d78a5a075c2b6429583721064140428f8d8e0dfa09ec42d027908c61188300851b0ca47b942758d4e386a103c59d040d09c61a087b2822f073408b4251a01e1f9a0e8c1d107ad091e01b8684848b1a74238413d81d204f211ec72d1a7508c618983090642274210ec79f1d2d023604688048393023444941bf837e07242524207848e295a0fbc24504b1077e05383c70701072611582251a6506fe6908dd3045237b20dcc1bf0372072414a8d7a83930a3c1468d80837f0d1414b8deb053635e20dcc29105160a4c6d541879b6e0f546894175991e086c67f41699dde0fe42df839a82cb059422b843d1b71044677989bf0221059e0b28ec1088a36ea0b2cdbd1d8610fc7624145828a3cf2090c0c702b10456072908082230fe41fb80bd0ab9042e23180ba81cf07a40fb80eb0ae21f0a03dc07b19a102e605c861e81c7014c1fe40df81c608c206dce4d07b234e2067c16902be06a205fc9bb03f6118205aceab07aa357a059c0b309a6134447640b3907e133c41c40a78b2e1c4a052c0e704e1026e67689bb017d026664282131a4501de0f88076810f021c16d4077822604dc7c4405982ce1ca2006c50f0a32146c20c8800800300342e8803f0932126c0008f5111590006006803f0932126c46e85d1193e003406a82f508160ed47c0801100b200040d88faf086615da000c059001a174401f849304aa007406a82f50d5e327c7c080130faa102c17383b500020af403b8207012202ca03bc059001a174401f8c9f0932)))) (q (q (ReplayFast.packedGroup 6 0x59c0dd8265024a0a8c15086a304a209340d3416784aa18741348d8701aa088c3578167054e05a20b3c2bd02ce07cc129416782ce361c11182bd02f20ae435780d504d218042d281d082f3095430e82230d5e361c20a826901aa2f340b4c64b07f615ca075c30301d5059e6c382a3020318742b3825d0ba2078a075c221020203aa09ccc2b003a1c4209ac2550c1e01940f1411b837a3bc208cc453001502962b382ca8123095411d85a104a60d441a980a5043d0236048808d044104562f0895c821f118c82240fb956e0db42958de881cb118c07240f78fe6007446340e5898a006c0db40e38fea100c46b40c991c2230446b8643106d02fe57681c5045d00ae026802a8163095412340a58332038a02fc25500bd014e02981dc813716647cb40838b060cda006c51d0019020623e822103921fba038c5ab069a159c03889d30b56283c49a881305fe174412689651fc602a410b8081065a21bc165848b1f75020646a8935130e3d440ea8dd5045a374438182090e1608d2038c8d50b5624d440982ff064e0ca44c38f5110de028c16581d503560acc38485d1049a1b6c68b8d2312ca084c064406d859e37a2030c1b107d901762a382b68017002c2d54045874a00fa015c06d0046031c02e8b26801732bc00585d11b8e084c6d4400b8ba2371c657800b1a26170c7d08d81005614b40628d8d008a01842b587950df2129c4a382251b5601c445883aa80e309dc2e88dc7195e3e846c0802b1692158c02d89bf1376077412680810b3d01862e88dc7195e3e846c0802b0a9a36cc03089be808b3e846c08dbd1fae22446d882251b5600cc6e283dd11a9002e0228d810ba2371c2e18dbd001636242a784010a8e36c2005ccaf1b7a031c2e88dc7008a360400e85c302ce15f43f785471ea236346d883ab04ee08a429583cf08020f7c49489bb1b561cc4284800b0576418c1a740458ba2371c65785c3005636f40638609008a36ca030c083003a161c051809b12a237140b58caf00c216ec10885d309fa36f418f83dd00e202846d8409b995e08ec6c681d31b56089404d8dc704220ae40dc88888137035403b8e2280c3007482d85bb00c2026c1918d8081370184657802b010717446e34061995e08ec6c68fa11b0201846d58225112608346d440619f423604120823b003a32bc05185bb169225440b5824f0ba2174c6e384fd1b7a084418f8071013602840408cf11b61011603080451b8d01865a485d105aa249c0fd86a1007d01160308045041e36a2030c227013e3632022c52d03b21bdc36a8739079e36c402280851b6e061c1e480c7195d011629f81cd0ec2165c07685d3017d01062cb813e805736246de802b008236c445880411b6214b40138d13030e031c3a285c301d900ae0138dbd1b12082c2a7852d03a6012c0228d13018e1d1461084c900c2170c6c6822b0d9216646d58edd03da08cc5b1802a808b36246de8041116236c2020c027041614b40258e910096082c2a7804503da08cc0208d130a5a0f746e286c3006636346d58225084e1324378840707dd011602582110a5a009c37f8edd0d9e1ce43c780610f3a101c0224081857e36a413d801480c73c240e8811a80bb3bb435e804d07d60eec1c2405780ae06d432a868b05b1015e12e82530b76092201cc13512b100de4d6801d1019007e118825f01620c3c18d89748033252440384031295001e01f81390682035424c8493000e03f40818799017200640b983b7051e10b408c40198ace126c00380fd02720d043cc8103016e347c082811d036200dc6ec828d003218743e4840904b1006612c86af000203ec34a40078926126424d8139068206c42b3805700c6001c00c801f076e137c19486690bde02041e1848f19da120c12281e304b9007e2b38063003e33b423a8499003206c4031801f09be159c24d8493000e0dac02b805d1de200e202ec0d50a26178c30540398682126400c81b100c6007c26f86690ace126c24980070bde0ffc6b280a507e603dc32e401f8032126426f8063092604e40d8834109361f442df851b0ece0af42b38499000e035433485ef0d3e120c1e18677014a168c1958faf00720ae200cc5670362126c24c849300c6001c09c834102f2117c0bd841700323f24194801f00ba1d9c3e882bd174501762b381b10926126c67680831e7214642cd8ef100ba0452041c58702d20fdc0d181f6803f3f2400f80e50aea020a072caab06ba1a4c79c83f6803f0d0481d87d0800f04e41a0842d000e00642158f830cd21f847db851b0fa20ffa003c42d0682007c26f84ad05fa3bcc04187d1000e146452b816881070fdc10383f880c7018c041819f1f11020e24983410362415407240638932159c24d813903621c3433b8707021e05fc38883290656018c26f86690bde1b1c82a87da80c70cac19482ff027205e47e4808302ca09bc0f3827d00c624320bfc17b051e04662f784de80af159c323847300ad04562b382dc80af035412e863f00ad03ee4d08e2081ef185c30c86910682124c24c849b09c6420c26f81b10fa203dc3c084930c32126430b84df06821a4427181b10936420c3e880f70fc218740b9832b0e1a029207bc59907fe3e5c08a40e3832e066c0bf40db843a3962068ce5f1d4218d4751402d805a089c5c2409385ee41542c98065204101a667a820d1ced) (q (ReplayFast.packedGroup 6 0xba001c00509e214dc03a82fb0012139428a85270a2e00ec29d800300be13e4024843b0a860e34145804080bf0bec272803b0a7600bc08a810f0a86034c22a868e8007149c29b82fb09ca00ec29d80750a2a14b428b8003053e0024017805f09f2118c08a810f085a150c069827d00a203cc060814720ad017e0248543010a09ec224876b00bd00ee004802f00760e7c7f04075805e1bb4004404988863bd43db402989e200164e78527000a13a439787430ef2145c31b8486800b1394017853d0a6e00bc00284f900ea012429d815b0e8e1b440148f1b0426145a03ad01d0a4d00160028074809322c40044005800a10ec22180970092017a04bc543010b002401784bf0a460aa45d34005800a1cc435e8084800b139c2748049083a106c002850506dd01263b2873f0109002601780490a86002403a850d09ce13a40c584bf012e12f409384f901b204a420e876d0df2032c274812709f2139c094802f0092150c004818b097e036420e87650eea1db437c8097097a01d431580b9090a1392093c04900120354017853d0a861784809817116f212bc0938526825301240048097097a00bc2a1818b097e01d428684e709d203642ed8435084613943b686f90172032e30382b10a2e14541158430817300bc32285270a2e09e43e780ca812f00bc2a185f10d0206140c0867f09d20bfc04b812902e60d8c6368a971106197c54040098092150c03a8367005e139c274812d001202e425e82af1636025c28a84f90de61cc43b1841b0baa41a205cc0090a4601d41b3812d0092150c286802f09ce054426c87870e6e1bcc06540978bc2025a004c5230092150c03a802f087613e42f08009012f0abc8344009897a148c286815100ea10ec27c844709ca01242a1802f0bc225742788367025a032c03a850d09d613a4299822b156e025c39880090a050126017804909f2178403a850d09d205dc293814f02d2408427d862b0c8a0f645b984e50e9e113c05c414f82ee149c017853d009213e4286807506ce04b4291814f02be2de20bbc04909f201d41b3850d09ce14ac0b8812d0a4611540a781ef15a505c603a852b005e14340b4828309f505a62cb8a8700360b92024c50d00ea00bc2218ed10d8a1cdc02483d920da13ea024c02f06e20124293415f805e139c274862b0c8a139422584d9090a1dd43c141278bb205a2072c17b0b0101d603a853b024e00bc29b85430a8e406c0d285150a4e13c4296804d15ce145a065c1e50a2901d629d8ee1005d017e2ed80d90589010625e816f00bd00be2798075008214ec286852f050600bc27d4041808213cc06583a5073e149c29b84f10e5e1d1c37c902b0a862c742a385148197139429f84f3072613ec06580e50c5618cc32d852681cb13a424087731dda1d2c3d284c081971144815854280833ef429d8041019613cc2978282819701d42864041808213ea05cc7790909010603a84f30a1a00bc7de853a805f010429385970172148c2d690550a82145401784590882150c83884f8805f00bc06584f101ca1cdc0ed40e589d21b143bc84f509f2039466984e4817300bc273824b07c6114c0af873b0e6e19b437c8787097a13640a78543163602e428a415f89ce092c1f1845309ad04b6286852307c614ea065ca891e261cba042c15b0a6d01d62d588b100ea3e8428a40758a7617442938075098213cc01a8085014213ec3a587510df202e62bd85168143007413688170145021629d8075098200742798085100e089425e89510a46114c41340858a76174429385d300ea13042e18085000606040c480cb0db21c2c0508517041e00d427985270a521a0c149863501722bac2a784f10a421ec402d87d712dd02862e88527010a000c0c4867f049a0284135812d044a083c44b40a1919e084429b407589e616ac2e1856700ea028429d85d1018a14bc29385211f42153c28a8035040a02e428b415b89d613a473d412b85860002027c04f0b5502761f581e2809f013c04e849700f73ef4000404f813a123435a85cb2076415424c807b036209fc0298149009e3bc431440b98c6a15a42bd407b813a01ec0ae8f570ace04ec0ad815f092e347c08e8105091a12640d8812b067101ee04e81e702e203f4081856701aa16f405c84971a3e1264246810502e63d5c19c817700f504ae0ee812a83cf159c04e80fd020616f405b87af0dca096a096c1af025901ae4b3806b1f8225a20d4c1a90375078e83d804d08b900ae6cd8d9f0056367200ac28903c6002c142801483c70a1c32441df8f12077c0f18635077a34320f1ce05044e0ef471d41df9c06089c1de8e3880930954024407984aa01e2049c2550125019612a806480ab095402a41dd84aa077a0a2c2550289033e12a80ce81bf095406f41d984aa0d620ebc2550fa905b612a816c83ab09542af41c984aa11fa0e3c25505bd071612a8864837709540fe41b784aa1f320dac2550eb506a612a86c0822f095408b41a784aa10220cfc2550905066e12a833a832f0954350418d84aa1a6a0c3c2550bd105fe12a861082f7095433c417984aa17aa0b4c2550c75059e12a865c829309540d4412584aa0a9208cc45502310406149800a800f001c6c381250291001e00382650201001e092861d000e09543598343024a04fc13186a2800f0bcc0038330824b095415e8d870c3a) (ReplayFast.packedGroup 6 0x116039801784ca00f407e8103009e06c42b380d5007e01bc32a8355093a02dc09b85a90d12015c0da8017008a01f4634407384a6040c01e8105193603f402781b10ace035405b81370162005c02b81bf00fa33b409c402d803e181c039802d1d4902262dd86dc810f03746b04031887a00c203fc1d500fd01de0e6807680cb0cdc03283328083174c2e58187085e01040eb406585da0ada02ec0151bd20a7474740098bba0022024c53d0b5a01948304041895e00de23281a6806b05fc091402391be00d401188a1049a16aa011c02311fe3c347e08900806b088c47f8035107a240c47588d1003a1ff40d7889906363eac40b88fc806b22644688903003a1ff447581af04ea1c943d187050e561d4c373808b02620c6404384d5032a3f7c17c818301121c6c32c8657053a100c3778c3f1dda0e1c1f340238ace1ff200cd03b1e7900467e081bd1a3e030c1b9400f8b5600742e88fbd0022003c01a8393006e193c01c902b092a151c0d18023003100de01a85ab0b96019401f402383720ae401140358b56007401a8547001e00442e985cb0a7e22c4815839301f207140d1814b037226544058041018e35aa01ac039007d003e00885ab1f7a14fc835800f0a8e00fc01c81a3003a174464f8fc1063d003e048853f0ec2069c2b085d30b9640ac39e800f1e7a06ec0e4824d0582078402e8aaa802316ac7de85470ba214fc39e829f112600fc00980111d9e40ac06a85d30b960e4c3d285ad207606fc2ca8049006a067c0f0403591ca224c1a481651156420415b849503be23aa011c5c3006e266404785cb0ba6008c4c081af136209d418d86a70e4a3eac38289a9045e085404e80ad12be085c04b897707ee1f842f78035085902b62e180371332023c011898113620c6c353809d035e3e1c0e985d1115e3bcc4c7802903e902764cf829b08b5008e1a6809d004617441268f51115e266400e80b50b0e40ec79e8c9e804714fc83585d11ea222bc2e180371332023c00e802312ee0ca405184b502220a6c14f40238a7e41ac2e8824d05fe257c45785c3006e26640478217017e267c0888022813b00a44c740978762170c01b8999011e02a40d78237095625dc4d4898f00521e02041c7d9058d01e634887c905920a840ec4073855a243a037c567097101861498635167d012e0cb80e4808b03a45c0404199fa0fac67b4039873e3ef201ac5ef08de3caa019c75f15f100b601c894e80570bb411c40238002151c64f40159b3e008c68780150081008e64e80231b4e174406380151b3203b46ce83d5008a17442a38d790a7215fc6c1804b040639ac36686d3005a00ca011c035002a366406380230a7e151c0158d791b3a1824416859701aa366c6c189bb0a4a01e201ac0151b32170c01580ed1b3900ae00a8d990a8e35e410880c707620f54015856700c21fd200ad005002900ce6858d8a802b00546c5806f1a1e0d9c06280010b5500560378d0f010635e401a8073044a365c0198c9d1b4a273c1ee8da701f6084439b873319e21e1c3c887590a0218ac070800b023200542fa8d9d205a09b41f4849f081a17b426d4073810601bc6878d79193a025c60e821100e5025e6bc836707a20f746ce8da50b2e00cc80882f7029a06e4655408380de3e84687406f80de01ce4e78da680df14ac64e80c70821006e3b081a8802b074c04181b9002a006c0638d0f00de02e46c5406f818e343c0198da5012e08441d8800b00de16440568d9b116202746cc83a91de601cc0a08731080a3bb44108715084a360c6d1810b1b4102b682483eb09761d0204ec59100de00cc6d28097001614c44588d99075201cc0a0806b0e621ccc2028eed0f2220842b585011742152c31884a30159006e0e9808304220ec400585310372005404b801b07d23bcc38c8d8b00de164409081411a1e01064588d988037074c0418027042202746cd800b0a6206e400a8277012e02bc68781591b160ba421980410036063413985d30b5102be0e981b9002a02bc05cc2e91c1d02be0e981b9006636942b280831b1622c46cc83a900e60c343988d831dda0e6405d8425075e118c6d0409787a60f546d280331a1d021e26a8157035902160fc81b7066a06ca041c08300be0aaa041ccb50f2e325a03ec56300b6045a03cc53f01da1d840d340758a523dfa030c39f007d000e33a8002800b15e42dc86af1f3a094c77981350d2218741c98004801b0414146800c8093066c0eb8465009100c6018871b0dee1b843778763053a055409984cd1e05017e14881008093107c0b34043831e3cf2020c23f176900f608e803e8007000c375403b836201e40e74007810e00ec00380af111e0b34445403b9112242c04382d3000e241a014c3930b2e04fc81d905505ee172c1d583af0002016c2e9802f0052194401d81a709623c9c26f403b800211a43dc862907e204ac0a4816d09ee138a017c77d039100a606a85cb0726165c09f83ab0002016c2e985b300520e4c2cb813f075e0eac2d6854120760bdc24d849117ba0fc401785bd1c7e029c03e8082805f3e4c0218061066e0ccc38f82b707820bb41384029803a0e4c2cb813f075600042e590550b5a16cc2e983af0a820bdc051826d205a05ac07a816107e205242368f2b06620adc08980de8013177c0d3400583760002001c2fb09ca000c01483a3007a))) (q (ReplayFast.packedGroup 5 0x338465d820f19f5005610d8cf8802732546428c8919260184646400b8a8e22c401c902b0016406c0078015004e009401b8012804f320c0068d231a3a34943918074804b22c4007800b002a406c81583d5072637f401b803c802b345c6f283d50726378a009ce031c0a38046f280251afd002e80d902b004e083400a800b03a600e4458853f193e0034034805d1d1e013429880131d0a111406b837d03ea0244835806d038639f2009c8b1001a003c29f873d0086004c14f804107c23a2a013c0370a7e19048358fbd116240ac005901b001e14fc01885ab0ec23f04840400b806e40ac00780391162159c802852d0422009c02b80450016005473c8e75033a34fc2c681470119002e1088565004e017c1df86f10f2214040438635018e014400540578a5a074c1a483bf0de21e4482385011ce618d475b4045a08e1e4c3c78403061500de29f873d0026010c82a8f830ec200da021cfbd0a7e1cf400985a909223e0a018c0311aea370c71e8ec70f4e3b2a018c04307b635cc68880311aed010e75f8db500623af201ecdff1bf600946be400d801a0d7a01dc89111aa232c3fa88e111ae038c055402d940a291401683e513d900b62b38347148a3f0412e401f9de6094a00bc5110a3e165c18340118aae1ba2006c099041e083464940039eae000c1268b1b0a8e000408d80948007013c2e88f57003a070401f8497049a000c0088001001a0c9c051903b00e21ebc05a814509660152008c0112036327a001cf57007e125c1268017064e000c1b0810701fe0a847e787ab0c4a16cc2d78eb51122032444e4003849a3d5c01f8499002e0c9c011848d092e00742e182ff003e20dc00187f900d623dc461819311c9000e04080b3005a17cc3ff88a3117e23e446481ab067a02a4086812f000500b604080b3005a1fc43ff81e901ed00b647081ab0d4a054c460401f803a08843f78895113622340d584d30d4a17cc0408152802f00fc24b800d0002347c1b08499004622a441b88b705a2005407888d8801b3d5c0e0824d0d7202141b081130f86157403c8042800f005c00380fd020600f40d8815d029202dc2b3825704a6007c0ae816f02e604140d880e7001a015200fd02b0001005e01e80fd0206166401d4007803e00f407e8103020a01140168375002e001c12980b7019e05f449a402d80ae007c01e80fd0206041402781b104a602dc0a48677019e04ec01f849b0059011601e80fd020604140d88044803f00f407e8103020a06c400f8045816202dc077401f808a00f40828c9b01fa040c0d8856701aa015c129825d016e04dc044867703e200fc24d81cb003e207a02bc6550b55) (q (ReplayFast.packedGroup 4 0x1e00485d1000a0eac2e98001003a001c14f85411f423d441da800d05963e4c1ad81b1003500360068d6e800f00141d5801d0076000c46e4005800a001c81d803f073e000402d83a317b9001e01f800507320042002c0050b7200fc2e9801f0ac61d9c03382e308d611a403f8149023e1d9c2b185d31376018c2a08f0902f200fc23481a7003a035417180350726165c02d8f3d000e11ac00785b3004a00ac15c81b900460082012c5b3091200740b1802d004a028c0328315011a0332012c9bb00b6158c03b8f3c803f001403d401180260002003c03f0a6a173c02580110b2a071c04189bb06e60002002c5d3007e0e7c0009055071616e406a85b3000a007c029809f0b2e00a401a85ad0a82001c13b81b9052a1e0405385bc800f165c2d68541007e00a41cf800113760e8c14c85b3004207d401182b504ce0ae400380ea8047165c2d6854103ea01dc02c40218b2e16b42a085b3003a008c01082b9021222ac06880db07be22bc050823c8043001c07a8081006608f200ac0eb06661cd2004c0150342002401f4015801600fa009c1a10015003e0f985bb0942011c017853d03a1002624d853f0c06002481b400d9a86084c647400b916200e4005837b0a8e406c010800d006e05d4009800f07260f5400a400d801e003414f839307aa) (ReplayFast.packedGroup 3 0x5ab000600042e585d1000a01241d640038ba2000400283ad00160eaa000c03f0ba2001c0018005003a013c63680a50126028c00081a30b96002482a81eb001a0ccc00a8d3b0e5a2862004c0070d6a3eb402784e08003000400489708003001c35a8fad0b2e1944009848d037a31b425890552076069c314870700a60002006c6b51f4e050c79585ef09ee11940928041013604f2004c0050aa9001e0028007027240ec2dc83fd03220664676801300aa0002003c007000a16e400483fd017a33b400c4009801214fc0004009800a001c06a80170b59))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22484 : (runProg 6 (evenMask 217) (s22484,get4 s22484 0) p22484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h68 h76 h84 h86 h88 h92 h102 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4789 u36 36) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R (R Z5749 u48 48) u126 126),Z972,Z972⟩,⟨Z2033,Z6531,Z2033,Z2033⟩,⟨Z3006,(R Z7272 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5177 u106 106) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R (R Z5839 u48 48) u106 106),Z1293,Z1293⟩,⟨(R (R Z2263 u36 36) u48 48),Z6708,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3239 63),(R (R Z7670 u92 92) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z491,(R Z5310 u84 84),Z491,Z491⟩,⟨Z1501,Z6072,Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R (R Z6866 u68 68) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R Z5538 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),Z6250,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2697 u84 84),Z7052,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4878,Z35,Z35⟩,⟨(R Z1072 u86 86),(R (R Z5772 u36 36) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2108,Z6568,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7356,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5220 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1320,Z5882,Z1320,Z1320⟩,⟨Z2300,(R Z6738 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3261 127),(R Z7715 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R Z5352 u86 86),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1518,Z6120,Z1518,Z1518⟩,⟨(R u113 Z2535 113),(R Z6910 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨(R u79 Z752 79),Z5564,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1847,Z6282,Z1847,Z1847⟩,⟨(R u113 Z2744 113),(R Z7112 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5074 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1161 88),(R (R Z5796 u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,Z6611,Z2144,Z2144⟩,⟨Z3108,(R (R Z7571 u92 92) u104 104),Z3108,Z3108⟩⟩,⟨⟨Z353,(R (R Z5248 u36 36) u84 84),Z353,Z353⟩,⟨Z1382,(R (R Z5984 u68 68) u92 92),Z1382,Z1382⟩,⟨Z2347,(R Z6760 u68 68),Z2347,Z2347⟩,⟨Z3320,(R Z7819 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5382 u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6155,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6974 u92 92),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3645⟩,⟨⟨(R u79 Z794 79),Z5626,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z6416,Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z7162,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3882⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5136,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1236,(R Z5821 u106 106),Z1236,Z1236⟩,⟨Z2212,Z6656,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z7639 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6031,Z1447,Z1447⟩,⟨(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R Z6821 u68 68) u92 92),(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126)⟩,Z3418⟩,⟨⟨Z705,Z5429,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6203,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z7006,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3696⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5694 u48 48),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1939,(R (R Z6467 u92 92) u104 104),Z1939,Z1939⟩,⟨(R u113 Z2946 113),(R Z7228 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4718 u48 48) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4816 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R Z5756 u36 36) u102 102),Z979,Z979⟩,⟨(R (R Z2051 u36 36) u48 48),Z6540,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z3015 u106 106),Z7284,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z256,(R (R Z5194 u84 84) u86 86),Z256,Z256⟩,⟨Z1298,(R (R Z5848 u48 48) u106 106),Z1298,Z1298⟩,⟨Z2273,(R (R Z6719 u68 68) u92 92),Z2273,Z2273⟩,⟨(R u127 Z3249 127),(R Z7679 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z502,(R Z5328 u86 86),Z502,Z502⟩,⟨Z1505,Z6080,Z1505,Z1505⟩,⟨(R u49 Z2515 49),(R Z6877 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3533⟩,⟨⟨(R u15 Z739 15),(R Z5543 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1796,Z6256,Z1796,Z1796⟩,⟨(R u49 Z2712 49),Z7067,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4890 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,(R (R Z5778 u36 36) u126 126),Z1084,Z1084⟩,⟨(R Z2130 u106 106),Z6579,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z7422,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5225 u36 36) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,Z5915,Z1324,Z1324⟩,⟨Z2318,(R Z6742 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z5362 u86 86) u126 126),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1529,Z6131,Z1529,Z1529⟩,⟨(R u49 Z2543 49),(R Z6920 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3617⟩,⟨⟨(R u79 Z757 79),(R Z5577 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6302 u92 92),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),(R Z7117 u92 92),(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5078 u36 36) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R (R (R Z5801 u102 102) u106 106) u126 126),Z1181,Z1181⟩,⟨Z2148,Z6620,Z2148,Z2148⟩,⟨Z3118,Z7596,Z3118,Z3118⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5257 u84 84) u126 126),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1390 u92 92),(R Z5995 u68 68),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2356,(R (R Z6767 u68 68) u92 92),Z2356,Z2356⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨Z680,(R (R (R Z5386 u48 48) u86 86) u102 102),Z680,Z680⟩,⟨(R Z1628 u24 24),Z6166,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z6981 u92 92),Z2594,Z2594⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5653 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6428,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 Z2886 118),Z7173,(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4034 u48 48)⟩⟩,⟨⟨⟨Z194,(R Z5144 u48 48),Z194,Z194⟩,⟨Z1265,Z5826,Z1265,Z1265⟩,⟨Z2223,Z6664,Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R (R Z7645 u92 92) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5281 u48 48) u84 84) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z6038,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6826 u68 68) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3458⟩,⟨⟨Z710,(R (R Z5490 u48 48) u106 106),Z710,Z710⟩,⟨(R Z1733 u36 36),Z6212,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2669,Z7013,Z2669,Z2669⟩,Z3703⟩,⟨⟨Z917,(R Z5715 u36 36),Z917,Z917⟩,⟨Z1977,(R Z6475 u92 92),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7235 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4858 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R (R Z5761 u36 36) u106 106),Z986,Z986⟩,⟨(R (R Z2056 u36 36) u48 48),Z6548,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u63 Z3024 63),Z7331,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z267,(R (R (R Z5198 u36 36) u84 84) u86 86),Z267,Z267⟩,⟨Z1302,(R Z5856 u126 126),Z1302,Z1302⟩,⟨(R u76 Z2277 76),(R Z6727 u68 68),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3253 127),Z7689,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5336 u48 48) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1510,Z6092,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6898,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3543⟩,⟨⟨(R u79 Z744 79),(R Z5549 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z6266 u104 104),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R Z7100 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4899 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5783 u36 36) u48 48),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2135,Z6587,Z2135,Z2135⟩,⟨Z3082,(R Z7431 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z331 79),(R Z5233 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1334,(R Z5956 u68 68),Z1334,Z1334⟩,⟨Z2329,(R Z6748 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3296 127),Z7755,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5371 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1548 u86 86) u126 126),Z6139,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2550 49),Z6933,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3632⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5583 u48 48) u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,Z6319,Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z7136,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5087 u86 86) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R (R Z5806 u102 102) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2152,(R Z6632 u104 104),Z2152,Z2152⟩,⟨(R Z3122 u92 92),Z7622,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5266 u84 84),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1398,(R Z6007 u68 68),Z1398,Z1398⟩,⟨Z2366,(R Z6778 u68 68),Z2366,Z2366⟩,Z3359⟩,⟨⟨Z691,(R (R Z5401 u86 86) u106 106),Z691,Z691⟩,⟨(R u88 Z1646 88),Z6172,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2610 49),(R Z6985 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5662 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1925,Z6446,Z1925,Z1925⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z7190 u92 92),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,(R Z4634 u48 48)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5156 u36 36) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1285,(R Z5831 u126 126),Z1285,Z1285⟩,⟨Z2235,Z6679,Z2235,Z2235⟩,⟨(R Z3199 u54 54),(R Z7651 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z478,(R (R Z5291 u84 84) u126 126),Z478,Z478⟩,⟨Z1482,Z6058,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6842 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489⟩,⟨⟨Z715,Z5509,Z715,Z715⟩,⟨Z1737,Z6222,Z1737,Z1737⟩,⟨(R Z2673 u36 36),(R Z7021 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3722⟩,⟨⟨Z960,(R Z5723 u102 102),Z960,Z960⟩,⟨Z2016,(R Z6491 u92 92),Z2016,Z2016⟩,⟨Z2965,Z7245,Z2965,Z2965⟩,(R Z4769 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4864 u36 36) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z5766 u36 36),Z1046,Z1046⟩,⟨Z2096,Z6556,Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R Z7338 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z275,(R (R Z5206 u84 84) u86 86),Z275,Z275⟩,⟨Z1306,Z5860,Z1306,Z1306⟩,⟨(R u76 Z2287 76),(R Z6733 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3257 127),Z7696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5342 u36 36) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,Z6104,Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6906,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3560⟩,⟨⟨(R u79 Z748 79),(R (R Z5555 u48 48) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z6275,Z1814,Z1814⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7108 u92 92),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5064 u84 84) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1154 u24 24),(R (R Z5789 u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,(R Z6603 u104 104),Z2140,Z2140⟩,⟨Z3094,(R Z7471 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5238 u84 84) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1340 u92 92),(R Z5963 u68 68),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2342,(R Z6755 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3300 127),(R Z7799 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5376 u36 36) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6147,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6970,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3639⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5599 u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1893,Z6336,Z1893,Z1893⟩,⟨(R u127 Z2840 127),(R Z7152 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5127,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5817 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2156,(R Z6643 u104 104),Z2156,Z2156⟩,⟨(R u63 Z3126 63),(R Z7633 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R Z6016 u68 68),Z1405,Z1405⟩,⟨(R Z2370 u48 48),(R Z6792 u68 68),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3392⟩,⟨⟨Z697,(R (R (R Z5414 u48 48) u86 86) u126 126),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6195,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6993,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3690⟩,⟨⟨Z887,(R Z5683 u48 48),Z887,Z887⟩,⟨Z1931,(R Z6456 u92 92),Z1931,Z1931⟩,⟨(R u49 Z2921 49),Z7216,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4678 u48 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5166,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1289,Z5835,Z1289,Z1289⟩,⟨Z2240,Z6692,Z2240,Z2240⟩,⟨(R Z3203 u54 54),(R Z7659 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z484,(R (R Z5302 u84 84) u126 126),Z484,Z484⟩,⟨Z1496,Z6064,Z1496,Z1496⟩,⟨(R Z2501 u104 104),(R Z6857 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3496⟩,⟨⟨Z719,Z5530,Z719,Z719⟩,⟨(R Z1762 u106 106),Z6242,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2690,(R Z7041 u92 92),Z2690,Z2690⟩,Z3729⟩,⟨⟨(R Z965 u84 84),Z5730,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6507 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2984,(R Z7265 u104 104),Z2984,Z2984⟩,(R (R Z4777 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4791 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R Z5753 u36 36) u102 102),Z973,Z973⟩,⟨Z2034,Z6535,Z2034,Z2034⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7275 u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z244,(R Z5179 u48 48),Z244,Z244⟩,⟨Z1295,(R Z5840 u106 106),Z1295,Z1295⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6713 u68 68),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3244 63),(R (R Z7672 u92 92) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5312 u84 84) u126 126),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1502,(R Z6075 u104 104),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R (R Z6868 u68 68) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3527⟩,⟨⟨(R u15 Z732 15),Z5540,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),Z6252,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2698 u84 84),(R Z7056 u92 92),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4879 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5773 u36 36) u106 106) u126 126),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2109,Z6571,Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z7361,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5221 u84 84) u126 126),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1321,Z5903,Z1321,Z1321⟩,⟨Z2303,(R Z6739 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3263 127),(R Z7717 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z5353 u36 36) u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1519,(R Z6124 u92 92),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6914,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3613⟩,⟨⟨(R u79 Z753 79),(R Z5570 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1852,Z6290,Z1852,Z1852⟩,⟨(R u113 Z2745 113),(R Z7113 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3847⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5075 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u88 Z1162 88),(R (R Z5797 u102 102) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,Z6615,Z2145,Z2145⟩,⟨Z3109,(R Z7575 u92 92),Z3109,Z3109⟩⟩,⟨⟨Z354,(R (R Z5251 u84 84) u106 106),Z354,Z354⟩,⟨Z1387,(R Z5987 u68 68),Z1387,Z1387⟩,⟨Z2348,(R Z6761 u68 68),Z2348,Z2348⟩,⟨Z3321,(R Z7822 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6156,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6975 u92 92) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5634 u48 48) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6419,Z1912,Z1912⟩,⟨Z2859,Z7167,Z2859,Z2859⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5137 u126 126),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1259,(R (R Z5822 u106 106) u126 126),Z1259,Z1259⟩,⟨Z2217,Z6659,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z7640 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5277 u84 84) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6032,Z1452,Z1452⟩,⟨(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z6822 u68 68) u92 92) u104 104),(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126)⟩,Z3420⟩,⟨⟨Z706,Z5462,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6204,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7008,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5704 u48 48) u126 126),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1942,(R (R Z6468 u92 92) u104 104),Z1942,Z1942⟩,⟨(R u113 Z2947 113),(R Z7230 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4817 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R (R (R Z5757 u36 36) u48 48) u102 102),Z980,Z980⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6543 u104 104),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R (R Z3016 u106 106) u126 126),Z7291,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z261,(R (R Z5195 u84 84) u86 86),Z261,Z261⟩,⟨Z1299,(R (R (R Z5849 u48 48) u106 106) u126 126),Z1299,Z1299⟩,⟨Z2274,(R Z6721 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3250 127),(R Z7682 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5329 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1507,Z6083,Z1507,Z1507⟩,⟨(R u49 Z2518 49),(R Z6882 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3536⟩,⟨⟨(R u15 Z741 15),(R (R Z5544 u36 36) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,Z6260,Z1797,Z1797⟩,⟨(R u49 Z2713 49),(R Z7070 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4892,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,(R (R Z5779 u36 36) u48 48),Z1093,Z1093⟩,⟨(R Z2131 u106 106),Z6580,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z7423 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5226 u84 84) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1331,Z5930,Z1331,Z1331⟩,⟨Z2319,(R Z6743 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3271 63),Z7745,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z5363 u36 36) u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1532,Z6132,Z1532,Z1532⟩,⟨(R u49 Z2544 49),Z6921,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3618⟩,⟨⟨(R u15 Z760 15),Z5579,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6306,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u126 126),Z7127,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u126 126),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u126 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5081 u86 86) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1216 88),(R Z5802 u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2149,Z6627,Z2149,Z2149⟩,⟨(R Z3119 u92 92),Z7604,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z5258 u36 36) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1392 u92 92),(R Z5996 u68 68),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2357,(R Z6768 u68 68),Z2357,Z2357⟩,⟨Z3352,Z7850,Z3352,Z3352⟩⟩,⟨⟨Z686,(R (R Z5393 u48 48) u86 86),Z686,Z686⟩,⟨Z1629,Z6167,Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z6982,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),Z6436,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7176 u92 92),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5146,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,(R Z5827 u126 126),Z1280,Z1280⟩,⟨Z2224,Z6671,Z2224,Z2224⟩,⟨(R Z3175 u126 126),(R Z7646 u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5283 u84 84) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,Z6040,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6828 u68 68) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3462⟩,⟨⟨Z711,(R Z5495 u48 48),Z711,Z711⟩,⟨(R Z1734 u36 36),Z6215,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2670 u36 36),Z7015,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3704⟩,⟨⟨Z922,(R (R Z5716 u36 36) u126 126),Z922,Z922⟩,⟨Z1978,(R Z6479 u92 92),Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R Z7237 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4859 u36 36) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z5762 u36 36),Z990,Z990⟩,⟨Z2083,Z6551,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z7332 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z269,(R (R (R Z5199 u84 84) u86 86) u102 102),Z269,Z269⟩,⟨Z1303,(R Z5857 u48 48),Z1303,Z1303⟩,⟨(R u76 Z2278 76),(R Z6728 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3254 127),(R Z7690 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5338 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1511,Z6099,Z1511,Z1511⟩,⟨(R u113 Z2527 113),Z6900,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R (R Z5550 u36 36) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z6267 u104 104),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7101,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5057 u84 84) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z5784 u36 36) u48 48),Z1129,Z1129⟩,⟨Z2137,Z6588,Z2137,Z2137⟩,⟨Z3085,(R Z7433 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5234 u84 84) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1335 u92 92),(R Z5957 u68 68),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2330,(R Z6749 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3297 127),Z7758,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5372 u86 86) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6140,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2551 49),(R Z6939 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3633⟩,⟨⟨(R u79 Z786 79),Z5584,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,(R Z6323 u104 104),Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z7144,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5104,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5807 u48 48) u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2153,(R Z6635 u104 104),Z2153,Z2153⟩,⟨(R Z3123 u92 92),Z7626,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z406,(R (R Z5267 u84 84) u126 126),Z406,Z406⟩,⟨Z1399,(R Z6008 u68 68),Z1399,Z1399⟩,⟨Z2367,(R Z6785 u68 68),Z2367,Z2367⟩,Z3375⟩,⟨⟨Z694,(R (R (R Z5402 u86 86) u106 106) u126 126),Z694,Z694⟩,⟨(R u88 Z1647 88),Z6184,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2621 113),Z6988,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3677⟩,⟨⟨Z864,(R (R Z5663 u36 36) u102 102),Z864,Z864⟩,⟨Z1926,Z6447,Z1926,Z1926⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7195 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,(R Z4636 u48 48)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5158 u102 102) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1286,(R Z5832 u48 48),Z1286,Z1286⟩,⟨Z2236,Z6687,Z2236,Z2236⟩,⟨Z3200,(R (R Z7653 u92 92) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z5294 u48 48) u84 84) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1483,Z6059,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6847 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3491⟩,⟨⟨Z716,Z5510,Z716,Z716⟩,⟨(R (R Z1759 u102 102) u106 106),Z6231,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2678,Z7024,Z2678,Z2678⟩,Z3725⟩,⟨⟨Z961,(R Z5725 u106 106),Z961,Z961⟩,⟨Z2019,Z6495,Z2019,Z2019⟩,⟨Z2977,Z7247,Z2977,Z2977⟩,(R Z4772 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4869 u102 102) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,(R (R Z5768 u36 36) u106 106),Z1048,Z1048⟩,⟨Z2104,Z6559,Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z7340 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z284,(R (R (R Z5207 u84 84) u86 86) u126 126),Z284,Z284⟩,⟨Z1307,(R Z5861 u126 126),Z1307,Z1307⟩,⟨(R u76 Z2288 76),(R Z6735 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3258 127),(R Z7705 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5345 u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,Z6106,Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z6907,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3561⟩,⟨⟨(R u79 Z749 79),(R Z5557 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,Z6276,Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R Z7109 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5069 u48 48) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),(R (R Z5792 u48 48) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,(R Z6604 u104 104),Z2141,Z2141⟩,⟨Z3099,(R Z7473 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5243 u48 48) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5964 u68 68),Z1341,Z1341⟩,⟨Z2343,(R Z6756 u68 68),Z2343,Z2343⟩,⟨Z3317,(R Z7800 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5377 u36 36) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6148,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),(R Z6971 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3641⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5606,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1894,Z6347,Z1894,Z1894⟩,⟨(R u127 Z2841 127),(R Z7154 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5128 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5818 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,(R Z6651 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7634 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5272 u36 36) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z6019 u68 68),Z1407,Z1407⟩,⟨Z2373,(R Z6817 u68 68),Z2373,Z2373⟩,Z3397⟩,⟨⟨Z702,(R (R Z5417 u86 86) u126 126),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6196,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6994 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3691⟩,⟨⟨Z888,(R Z5687 u106 106),Z888,Z888⟩,⟨Z1933,(R Z6459 u92 92),Z1933,Z1933⟩,⟨(R u49 Z2932 49),(R Z7220 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4680 u48 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5168 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R Z5836 u126 126),Z1290,Z1290⟩,⟨Z2241,Z6699,Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R (R Z7660 u92 92) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z5303 u48 48) u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1497,Z6067,Z1497,Z1497⟩,⟨(R Z2502 u104 104),(R Z6860 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3498⟩,⟨⟨Z720,(R Z5531 u126 126),Z720,Z720⟩,⟨(R (R Z1763 u102 102) u106 106),Z6244,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2694,Z7042,Z2694,Z2694⟩,Z3730⟩,⟨⟨(R Z966 u84 84),(R Z5731 u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),Z6512,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2989,Z7266,Z2989,Z2989⟩,(R (R Z4780 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4792 u86 86) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R (R (R Z5754 u36 36) u102 102) u106 106),Z974,Z974⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨(R Z3013 u126 126),(R Z7277 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z247,(R Z5188 u48 48),Z247,Z247⟩,⟨Z1296,(R (R Z5843 u48 48) u106 106),Z1296,Z1296⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6714 u68 68),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u63 Z3247 63),(R Z7675 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5323 u48 48) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1503,(R Z6076 u104 104),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R Z6873 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3528⟩,⟨⟨(R u15 Z734 15),(R Z5541 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),Z6254,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2699 u84 84),Z7058,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4883 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1081,(R (R Z5775 u36 36) u48 48),Z1081,Z1081⟩,⟨Z2121,Z6572,Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7387,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5222 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1322,(R Z5907 u92 92),Z1322,Z1322⟩,⟨Z2312,(R Z6740 u68 68),Z2312,Z2312⟩,⟨(R u63 Z3265 63),Z7729,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z5359 u48 48) u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1520,Z6127,Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6916,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615⟩,⟨⟨(R u79 Z754 79),(R Z5573 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1858,Z6291,Z1858,Z1858⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u126 126),(R Z7114 u92 92),(R (R u118 (R Z2800 u102 102) 118) u126 126),(R (R u118 (R Z2800 u102 102) 118) u126 126)⟩,Z3848⟩⟩,⟨⟨⟨Z88,(R Z5076 u86 86),Z88,Z88⟩,⟨(R u88 Z1165 88),(R (R (R Z5798 u48 48) u102 102) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,⟨Z3111,(R Z7577 u92 92),Z3111,Z3111⟩⟩,⟨⟨Z364,(R (R Z5254 u48 48) u84 84),Z364,Z364⟩,⟨(R Z1388 u92 92),(R Z5991 u68 68),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2354,(R Z6763 u68 68),Z2354,Z2354⟩,⟨Z3324,(R Z7829 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z669,(R (R Z5384 u86 86) u102 102),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6159,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6978 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5639 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1917,Z6420,Z1917,Z1917⟩,⟨(R (R Z2881 u24 24) u54 54),Z7169,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5138 u36 36),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1260,Z5823,Z1260,Z1260⟩,⟨Z2218,Z6660,Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z7642 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5278 u84 84) u102 102) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6035,Z1470,Z1470⟩,⟨Z2401,(R (R Z6823 u68 68) u92 92),Z2401,Z2401⟩,Z3452⟩,⟨⟨Z707,(R (R Z5464 u36 36) u102 102),Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6207 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z7009 u104 104),Z2647,Z2647⟩,Z3699⟩,⟨⟨(R Z914 u84 84),(R (R Z5708 u36 36) u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1948 u54 54),(R Z6471 u92 92),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2952 113),(R (R Z7231 u92 92) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4822 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z5759 u36 36) u102 102),Z984,Z984⟩,⟨(R Z2053 u36 36),(R Z6544 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3017 u106 106) u126 126),Z7296,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨Z262,(R (R Z5196 u84 84) u86 86),Z262,Z262⟩,⟨Z1300,(R Z5853 u48 48),Z1300,Z1300⟩,⟨(R u76 Z2275 76),(R Z6722 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3251 127),(R Z7684 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5330 u36 36) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,Z6088,Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6884,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3538⟩,⟨⟨(R u79 Z742 79),(R Z5546 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z6262,Z1798,Z1798⟩,⟨(R u49 Z2717 49),Z7081,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4893 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5781 u36 36),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2133 u106 106),Z6583,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R Z7424 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5228 u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1332,Z5951,Z1332,Z1332⟩,⟨Z2326,(R Z6745 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3273 63),(R Z7750 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5366 u86 86) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1538,Z6135,Z1538,Z1538⟩,⟨(R u49 Z2545 49),Z6928,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3619⟩,⟨⟨(R u15 Z761 15),(R Z5581 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6311,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R u118 (R (R Z2804 u86 86) u102 102) 118) u126 126),Z7131,(R (R u118 (R (R Z2804 u86 86) u102 102) 118) u126 126),(R (R u118 (R (R Z2804 u86 86) u102 102) 118) u126 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5084 u48 48) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),(R (R Z5803 u48 48) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2150,Z6628,Z2150,Z2150⟩,⟨(R Z3120 u92 92),Z7611,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5259 u84 84) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,(R Z5999 u68 68),Z1395,Z1395⟩,⟨Z2358,(R Z6774 u68 68),Z2358,Z2358⟩,Z3353⟩,⟨⟨Z688,(R (R Z5398 u86 86) u106 106),Z688,Z688⟩,⟨(R Z1630 u24 24),Z6168,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6983,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5659 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z6440,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2892 88),Z7177,(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R (R Z4574 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5147 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1282,(R Z5828 u48 48),Z1282,Z1282⟩,⟨Z2225,Z6672,Z2225,Z2225⟩,⟨Z3196,(R Z7648 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z459,(R (R (R Z5284 u84 84) u102 102) u126 126),Z459,Z459⟩,⟨Z1480,Z6052,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6832 u68 68) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3465⟩,⟨⟨Z713,(R Z5499 u48 48),Z713,Z713⟩,⟨(R Z1735 u36 36),Z6219,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2671 u36 36),(R Z7018 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3706⟩,⟨⟨Z940,(R (R Z5718 u102 102) u106 106),Z940,Z940⟩,⟨Z2001,(R Z6480 u92 92),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7241 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4767 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4861 u36 36) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5763 u36 36),Z1023,Z1023⟩,⟨Z2084,Z6552,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7333 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z270,(R (R (R Z5201 u84 84) u86 86) u106 106),Z270,Z270⟩,⟨Z1304,(R Z5858 u48 48),Z1304,Z1304⟩,⟨Z2285,(R Z6730 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3255 127),Z7693,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5339 u86 86) u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1512,Z6100,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z6901,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3555⟩,⟨⟨(R u79 Z746 79),(R Z5551 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,Z6270,Z1812,Z1812⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7106,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5062 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5785 u36 36) u48 48) u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2138,Z6599,Z2138,Z2138⟩,⟨Z3086,Z7436,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z335 79),(R Z5236 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1336 u92 92),(R Z5959 u68 68),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2338,(R (R Z6752 u68 68) u92 92),Z2338,Z2338⟩,⟨(R u127 Z3298 127),Z7765,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5373 u36 36) u86 86) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z6143 u104 104),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6943,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3635⟩,⟨⟨(R u79 Z787 79),(R Z5586 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,Z6328,Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z7149,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5113,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5813 u48 48) u102 102) u126 126),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2154,(R Z6639 u104 104),Z2154,Z2154⟩,⟨Z3124,Z7629,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5268 u36 36) u84 84) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z6011 u68 68),Z1401,Z1401⟩,⟨Z2368,(R Z6789 u68 68),Z2368,Z2368⟩,Z3378⟩,⟨⟨Z695,(R (R Z5404 u48 48) u86 86),Z695,Z695⟩,⟨(R Z1655 u92 92),(R Z6186 u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2622 113),Z6989,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3680⟩,⟨⟨Z875,(R (R Z5665 u36 36) u106 106),Z875,Z875⟩,⟨Z1928,(R Z6450 u92 92),Z1928,Z1928⟩,⟨Z2912,Z7199,Z2912,Z2912⟩,(R (R Z4658 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5159 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,(R Z5833 u48 48),Z1287,Z1287⟩,⟨Z2237,Z6688,Z2237,Z2237⟩,⟨(R Z3201 u54 54),(R Z7654 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5296 u84 84) u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1494,Z6060,Z1494,Z1494⟩,⟨Z2492,(R Z6853 u68 68),Z2492,Z2492⟩,Z3493⟩,⟨⟨Z717,Z5521,Z717,Z717⟩,⟨(R (R Z1760 u102 102) u106 106),Z6234,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2684,Z7031,Z2684,Z2684⟩,Z3726⟩,⟨⟨Z963,Z5726,Z963,Z963⟩,⟨Z2022,Z6500,Z2022,Z2022⟩,⟨Z2978,Z7249,Z2978,Z2978⟩,(R (R Z4774 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4876 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R (R Z5769 u36 36) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,Z6560,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z7342 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5212 u36 36) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1308,(R Z5863 u48 48),Z1308,Z1308⟩,⟨(R Z2289 u106 106),(R (R Z6736 u68 68) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3259 127),Z7708,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5348 u48 48) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1516,Z6108,Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6908,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u79 Z750 79),(R (R Z5558 u102 102) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6278,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z7110 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5071 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1158 88),(R Z5794 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z6607,Z2142,Z2142⟩,⟨Z3100,Z7483,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),(R Z5245 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5966 u68 68),Z1343,Z1343⟩,⟨Z2344,(R (R Z6757 u68 68) u104 104),Z2344,Z2344⟩,⟨Z3318,Z7805,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6151,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6972 u92 92),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3642⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5615 u36 36),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1896,Z6407,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z7157 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5131 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5819 u48 48) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2191,(R Z6652 u104 104),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z7635 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z6027 u68 68),Z1409,Z1409⟩,⟨Z2378,(R (R Z6818 u68 68) u92 92),Z2378,Z2378⟩,Z3412⟩,⟨⟨Z703,Z5418,Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6199,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6997,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3692⟩,⟨⟨Z889,(R (R Z5689 u48 48) u106 106),Z889,Z889⟩,⟨Z1935,(R Z6460 u92 92),Z1935,Z1935⟩,⟨(R u113 Z2940 113),Z7226,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4694 u48 48)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5170,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R Z5837 u126 126),Z1291,Z1291⟩,⟨Z2242,Z6700,Z2242,Z2242⟩,⟨(R u63 Z3234 63),(R Z7664 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5305 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,Z6068,Z1499,Z1499⟩,⟨(R Z2504 u104 104),(R Z6862 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3500⟩,⟨⟨Z721,(R Z5532 u36 36),Z721,Z721⟩,⟨Z1782,(R Z6246 u92 92),Z1782,Z1782⟩,⟨(R Z2695 u84 84),Z7045,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3732⟩,⟨⟨(R Z967 u84 84),(R (R Z5737 u106 106) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),Z6519,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2990,Z7269,Z2990,Z2990⟩,(R Z4782 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4795 u48 48) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z978,(R (R Z5755 u36 36) u102 102),Z978,Z978⟩,⟨Z2046,Z6539,Z2046,Z2046⟩,⟨(R (R Z3014 u106 106) u126 126),Z7279,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨Z255,(R (R Z5189 u48 48) u126 126),Z255,Z255⟩,⟨Z1297,(R Z5845 u106 106),Z1297,Z1297⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z6715 u68 68),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3248 127),(R Z7677 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z5327 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1504,Z6079,Z1504,Z1504⟩,⟨(R u49 Z2514 49),(R Z6875 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3531⟩,⟨⟨(R u15 Z738 15),(R (R Z5542 u36 36) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1789 u36 36),Z6255,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z7062,Z2700,Z2700⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4885 u48 48) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5777 u36 36),Z1082,Z1082⟩,⟨Z2122,(R Z6575 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7389,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5224 u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1323,Z5911,Z1323,Z1323⟩,⟨Z2316,(R (R Z6741 u68 68) u104 104),Z2316,Z2316⟩,⟨(R u63 Z3268 63),(R Z7741 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z5361 u86 86),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1527,Z6128,Z1527,Z1527⟩,⟨Z2541,Z6917,Z2541,Z2541⟩,Z3616⟩,⟨⟨(R u79 Z755 79),Z5575,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1865 u104 104),Z6292,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z7115 u92 92),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5077 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,(R (R Z5800 u102 102) u106 106),Z1171,Z1171⟩,⟨Z2147,Z6619,Z2147,Z2147⟩,⟨Z3114,Z7587,Z3114,Z3114⟩⟩,⟨⟨Z366,(R Z5255 u84 84),Z366,Z366⟩,⟨(R Z1389 u92 92),(R Z5992 u68 68),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2355,(R Z6764 u68 68),Z2355,Z2355⟩,⟨Z3326,Z7837,Z3326,Z3326⟩⟩,⟨⟨Z671,(R (R Z5385 u86 86) u102 102),Z671,Z671⟩,⟨Z1606,Z6160,Z1606,Z1606⟩,⟨(R u113 Z2577 113),(R Z6979 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5643 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6423 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u24 24) u54 54),Z7171,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,(R Z4009 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5141 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1262,(R Z5824 u48 48),Z1262,Z1262⟩,⟨Z2219,Z6663,Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z7644 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5279 u84 84) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6036,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6824 u68 68) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3456⟩,⟨⟨Z708,(R (R Z5466 u36 36) u106 106),Z708,Z708⟩,⟨Z1712,Z6211,Z1712,Z1712⟩,⟨Z2656,Z7012,Z2656,Z2656⟩,Z3701⟩,⟨⟨(R Z915 u86 86),(R (R Z5710 u36 36) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1949 u54 54),(R Z6472 u92 92),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2953 113),(R Z7233 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4758 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R (R Z5760 u36 36) u102 102) u126 126),Z985,Z985⟩,⟨(R (R Z2055 u36 36) u48 48),Z6547,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u63 Z3023 63),Z7304,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z263,(R (R Z5197 u84 84) u86 86),Z263,Z263⟩,⟨Z1301,Z5855,Z1301,Z1301⟩,⟨Z2276,(R (R Z6724 u68 68) u104 104),Z2276,Z2276⟩,⟨(R u127 Z3252 127),(R Z7686 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5333 u86 86) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1509,Z6091,Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z6889 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3540⟩,⟨⟨(R u79 Z743 79),(R (R Z5547 u36 36) u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z6264,Z1799,Z1799⟩,⟨(R u49 Z2718 49),(R Z7095 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4894 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5782 u36 36) u126 126),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2134 u106 106),Z6584,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,(R (R Z7427 u92 92) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5231 u48 48) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1333,(R Z5955 u68 68),Z1333,Z1333⟩,⟨Z2327,(R Z6747 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3295 127),(R Z7751 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5369 u48 48) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1547 u86 86),Z6136,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2549 49),Z6929,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620⟩,⟨⟨(R u15 Z766 15),(R Z5582 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6316,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u126 126),Z7133,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u126 126),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u126 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5086 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1218 88),(R Z5805 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2151,(R Z6631 u104 104),Z2151,Z2151⟩,⟨(R Z3121 u92 92),(R Z7617 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5264 u48 48) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1396,(R (R Z6003 u68 68) u104 104),Z1396,Z1396⟩,⟨Z2365,(R Z6776 u68 68),Z2365,Z2365⟩,Z3357⟩,⟨⟨Z689,(R (R (R Z5399 u48 48) u86 86) u106 106),Z689,Z689⟩,⟨(R Z1631 u24 24),Z6170,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6984,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5661,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z6445,Z1923,Z1923⟩,⟨(R u118 Z2896 118),Z7185,(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R (R Z4593 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5148 u36 36) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,Z5830,Z1283,Z1283⟩,⟨Z2229,Z6675,Z2229,Z2229⟩,⟨(R Z3198 u54 54),(R Z7649 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z466,(R (R Z5288 u48 48) u84 84),Z466,Z466⟩,⟨Z1481,(R Z6056 u92 92),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6836 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3488⟩,⟨⟨Z714,(R Z5504 u48 48),Z714,Z714⟩,⟨(R Z1736 u36 36),Z6220,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2672 u36 36),(R Z7019 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3718⟩,⟨⟨Z941,(R Z5719 u102 102),Z941,Z941⟩,⟨Z2015,(R Z6482 u92 92),Z2015,Z2015⟩,⟨Z2961,Z7244,Z2961,Z2961⟩,(R (R Z4768 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4863 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R (R Z5764 u36 36) u48 48),Z1025,Z1025⟩,⟨Z2095,Z6555,Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R (R Z7336 u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z272,(R (R (R Z5204 u48 48) u84 84) u86 86),Z272,Z272⟩,⟨Z1305,(R (R Z5859 u48 48) u126 126),Z1305,Z1305⟩,⟨(R u76 Z2286 76),(R Z6731 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3256 127),Z7694,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5341 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,Z6103,Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R Z6905 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3559⟩,⟨⟨(R u79 Z747 79),(R (R Z5552 u102 102) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,Z6272,Z1813,Z1813⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7107 u92 92),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5063 u36 36) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R (R Z5788 u36 36) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z6600,Z2139,Z2139⟩,⟨Z3091,(R Z7437 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5237 u36 36) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1338 u92 92),(R Z5960 u68 68),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2341,(R Z6753 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3299 127),(R Z7781 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z6144 u104 104),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2569 113),Z6945,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3637⟩,⟨⟨(R u79 Z788 79),(R Z5598 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,Z6331,Z1892,Z1892⟩,⟨(R u127 Z2837 127),Z7151,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5114 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5816 u102 102) u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2155,(R Z6640 u104 104),Z2155,Z2155⟩,⟨(R u63 Z3125 63),Z7631,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5269 u36 36) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z6015 u68 68),Z1403,Z1403⟩,⟨(R Z2369 u48 48),(R Z6790 u68 68),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3380⟩,⟨⟨Z696,(R (R Z5408 u48 48) u86 86),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6190,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6991,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3689⟩,⟨⟨Z886,(R (R Z5671 u36 36) u126 126),Z886,Z886⟩,⟨Z1929,(R Z6455 u92 92),Z1929,Z1929⟩,⟨(R u49 Z2920 49),(R Z7215 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4660 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5165 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1288,(R (R Z5834 u48 48) u126 126),Z1288,Z1288⟩,⟨Z2238,Z6691,Z2238,Z2238⟩,⟨(R Z3202 u54 54),(R Z7657 u92 92),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5297 u84 84) u106 106) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1495,Z6063,Z1495,Z1495⟩,⟨Z2493,(R Z6855 u68 68),Z2493,Z2493⟩,Z3495⟩,⟨⟨Z718,(R Z5528 u48 48),Z718,Z718⟩,⟨(R Z1761 u102 102),Z6236,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2687,Z7035,Z2687,Z2687⟩,Z3727⟩,⟨⟨(R Z964 u84 84),(R Z5728 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),Z6503,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2981,(R Z7250 u104 104),Z2981,Z2981⟩,(R (R Z4775 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5770 u36 36) u48 48) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2107,Z6567,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7350,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5218 u48 48) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1319,(R Z5864 u48 48),Z1319,Z1319⟩,⟨Z2295,(R Z6737 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z7714 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z5350 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1517,Z6112,Z1517,Z1517⟩,⟨(R u113 Z2534 113),Z6909,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3594⟩,⟨⟨(R u79 Z751 79),(R Z5562 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1846,Z6280,Z1846,Z1846⟩,⟨(R u113 Z2743 113),(R (R Z7111 u92 92) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5072 u84 84) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R (R Z5795 u102 102) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,Z6608,Z2143,Z2143⟩,⟨Z3105,(R Z7567 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5246 u84 84) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R Z5968 u68 68),Z1381,Z1381⟩,⟨Z2345,(R Z6759 u68 68),Z2345,Z2345⟩,⟨Z3319,Z7816,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6152,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6973 u92 92),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3644⟩,⟨⟨(R u79 Z793 79),(R Z5623 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,Z6412,Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z7159,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5134 u48 48),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,(R Z5820 u106 106),Z1235,Z1235⟩,⟨Z2210,Z6655,Z2210,Z2210⟩,⟨(R u63 Z3140 63),(R (R Z7636 u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5275 u36 36) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z6028 u68 68),Z1412,Z1412⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R Z6819 u68 68) u92 92),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,Z3417⟩,⟨⟨Z704,(R Z5427 u48 48),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6998,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3694⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5692 u106 106) u126 126),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1937,(R Z6464 u92 92),Z1937,Z1937⟩,⟨(R u113 Z2943 113),(R Z7227 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4714 u48 48)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5174 u48 48) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R Z5838 u106 106),Z1292,Z1292⟩,⟨Z2245,Z6707,Z2245,Z2245⟩,⟨(R u63 Z3235 63),(R (R Z7669 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5308 u48 48) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1500,Z6071,Z1500,Z1500⟩,⟨(R Z2505 u104 104),(R (R Z6863 u68 68) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3505⟩,⟨⟨(R u15 Z726 15),(R Z5533 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,(R Z6248 u92 92),Z1783,Z1783⟩,⟨(R Z2696 u84 84),(R Z7046 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3735⟩,⟨⟨Z969,(R Z5739 u48 48),Z969,Z969⟩,⟨Z2029,Z6520,Z2029,Z2029⟩,⟨Z2995,Z7271,Z2995,Z2995⟩,(R (R Z4783 u84 84) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22484 ok22484)
