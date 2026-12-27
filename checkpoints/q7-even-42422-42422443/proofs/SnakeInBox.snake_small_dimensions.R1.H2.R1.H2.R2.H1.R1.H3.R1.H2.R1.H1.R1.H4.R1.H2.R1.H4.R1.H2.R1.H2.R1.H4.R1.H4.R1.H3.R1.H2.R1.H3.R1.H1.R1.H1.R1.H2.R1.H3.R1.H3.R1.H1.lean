import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 9002956965054864048184) (lf 90117)) (node (lf 125356406513826) (lf 119852807749656) (lf 125356406513826) (lf 125356406513826)) (node (lf 59928551710733) (lf 105012488110088) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823949) (lf 7453367388276404027404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 102816619602099) (lf 95661806960684) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 1826854) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 7969876226739257507860) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 117660831105068) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 9150404814656219037748) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029609626) (lf 14496235583) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 9002893903664964468772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 981902377450422358) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878649893058) (lf 117653516222528) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 7453313342881852227592) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8707664936990316838954) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3162451) (lf 13154189380) (lf 1335443)) (node (lf 7046897701) (lf 1117005965339246616) (lf 7046897701) (lf 7046897701)) (node (lf 1062970472097464516) (lf 105012756545548) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194287) (lf 129751768203276) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957888523) (lf 89619861700624) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864357) (lf 112155286831148) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 882810542271004722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 8707809040083765051412) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 837769597188259894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 8043699249423435006004) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 1099000919389798492) (lf 8389369885) (lf 8389369885)) (node (lf 16980549869) (lf 972867686445547556) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345237) (lf 79170474868752) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489772093634) (lf 927851480038883400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986815079) (lf 134149546344456) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 8117540263416377835562) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 1098986069003403332) (lf 11074084997)) (node (lf 837765199679471754) (lf 900805692213264412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 1099000914557960212) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 90169885884436) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 112161125400600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025301) (lf 981896874993221676) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901717) (lf 945860937456959544) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554777) (lf 1062939679260983332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838659603) (lf 109964249595968) (lf 5838659603) (lf 5838659603)) (node (lf 16980025501) (lf 981884780365217846) (lf 16980025501) (lf 16980025501)) (node (lf 1827023) (lf 81372987424776) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 1062942977795899430) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 109955994976280) (lf 1826971) (lf 1826971)) (node (lf 119310502125765) (lf 1135019264605585484) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 6789140486433576091660) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 7748515314347014651954) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 129757136912476) (lf 13355835527)) (node (lf 1071961176664260750) (lf 8043681221830785957916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076883) (lf 1004418176631062564) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867109) (lf 8707628896098669903892) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 89620667334684) (lf 11745222795) (lf 11745222795)) (node (lf 855785096552530070) (lf 810743596075876398) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794139) (lf 1062972120760156228) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 801730900605157412) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 138551552344128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 981886979388637242) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 882780298319020040) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 13556596774) (lf 8658034753) (lf 8658034753))) (node (node (lf 532513) (lf 1116991671687872536) (lf 532513) (lf 532513)) (node (lf 113813212455051) (lf 1117024657037197396) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224444023324234301610) (lf 7453250294686092181516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 8707746009480191049784) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 990893080071340088) (lf 1106053)) (node (lf 3691372583) (lf 918844280247222296) (lf 3691372583) (lf 3691372583)) (node (lf 59929625468941) (lf 860277698176778252) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399416036) (lf 8707745985290935238668) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 98961684070444) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 134155384815654) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 9002893894868871446548) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422773267) (lf 138549404860460) (lf 3422773267) (lf 3422773267)) (node (lf 8120639541) (lf 98961684168756) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 1826920) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025499227553884) (lf 9002902910864219226148) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 1135026963804553306) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026932878448541828) (lf 138546787287104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 828737105206640648) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 7969822195638356869162) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342675) (lf 8117513256112264724548) (lf 872488965)) (node (lf 1333122668064718856) (lf 136347495596056) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8707854107422429315212) (lf 860277698713649172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 8707836057283482812428) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 89619862028304) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 119852807749676) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 14966734898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 990873288862040084) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 100066497560630) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824107) (lf 8043708256622689763380) (lf 12550824107) (lf 12550824107)) (node (lf 139103053766861) (lf 6051162634893771505672) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056891) (lf 9003001990056021557284) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 981863889644453904) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 1135017065582329928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1062924286098735112) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1062942977796407338) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 134153707094086) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 6715425576528734748700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 860285396368900132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 738671709728833556) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095354028164) (lf 117658683621400) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 113255335444524) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865689) (lf 1004421476508172344) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283577) (lf 7231889378995314442276) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 113260637044800) (lf 12282159239) (lf 12282159239)) (node (lf 16912957596) (lf 7527172402059630149686) (lf 16912957596) (lf 16912957596)) (node (lf 193522637176864) (lf 6567779555349635563528) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023615) (lf 12348489766) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 117653515894808) (lf 1564815) (lf 1564815)) (node (lf 118760746303684) (lf 9150666036628746534988) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960523) (lf 7969732107153134878732) (lf 7449960523) (lf 7449960523)) (node (lf 3457325) (lf 120958225186866) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677860873) (lf 3408241) (lf 134156257230956) (lf 1677860873)) (node (lf 16107552912) (lf 8043699236229295472668) (lf 16107552912) (lf 16107552912)) (node (lf 51132995625029) (lf 1004423674189283364) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 7969795161945964691476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 98966985670700) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220161174) (lf 837765192497971246) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 7969822192339821985828) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 1080976068271767587) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 1080973869248479296) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1098953083654029320) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 1098993765584617510) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 100061195714584) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 122606552866852) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 6789203536828359393292) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440955) (lf 891813888269008952) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 108864805060676) (lf 1597573)) (node (lf 56628540137479) (lf 1117002666804314136) (lf 56628540137479) (lf 56628540137479)) (node (lf 112713566560397) (lf 860285394758287372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399366860) (lf 111060070252556) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 918834384642424876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713690646) (lf 1004418177033715754) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147479) (lf 118757188632596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 107214061174830) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 7527172400960118521908) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 1004421478253002834) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 118758262374436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 1116971880478343184) (lf 10537361557) (lf 10537361557)) (node (lf 98531217785703672605851654) (lf 1135039055815114816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 107763548586026) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 8117540277710028996676) (lf 1409392645)) (node (lf 32438613270539) (lf 1117010363385823256) (lf 32438613270539) (lf 32438613270539)) (node (lf 1504262753983447054) (lf 1004410478975811604) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 70926084186217) (lf 1098955282677825548) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 81000834017453136196747268) (lf 13086588952) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443154611) (lf 918844280247222316) (lf 16443154611) (lf 16443154611)) (node (lf 48934106603545) (lf 1099000916571226162) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926621122665) (lf 801730896981180452) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 810733704834072708) (lf 102265520652346) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16845856939) (lf 9150666023434607001652) (lf 16845856939) (lf 16845856939)) (node (lf 138553297944780) (lf 7305541231908302716936) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093889000144529899582) (lf 801734195516096550) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1319067) (lf 85767544340504) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 9150666034429723279432) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 7231790286609372577804) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 101167015591986) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3260771) (lf 129755928952906) (lf 1105927)) (node (lf 59926403915789) (lf 900805692213428252) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 882810541331480612) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 828743699055034388) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 136352529055768) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 131948912214060) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426767385) (lf 1062972119954849848) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284664) (lf 765702103586127908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759301653) (lf 117658683621440) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 9150503894947532996662) (lf 516151) (lf 516151)) (node (lf 876647) (lf 90169080578056) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1062950674377408550) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 138546786959384) (lf 2214830097) (lf 2214830097)) (node (lf 118760746287240) (lf 1135020364117213262) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846266603) (lf 765688905285812236) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 9002983983354093436978) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 9003002015344788996178) (lf 110510650499207)) (node (lf 1466419) (lf 927827290783072284) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1098983323445657636) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 7748461254658811691028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971768328) (lf 13086752812) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813337) (lf 95663149285422) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139035) (lf 13557555274) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 9002839860469435924516) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 963883580894396494) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 963882476215304256) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 765686710423339016) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 120953259130918) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 102260219002904) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 122604673613832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016382146554406048989228) (lf 7305739392490930634764) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375425) (lf 8707773031077955321912) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8707773037675025088580) (lf 1597575)) (node (lf 3825524745) (lf 981896874993221656) (lf 3825524745) (lf 3825524745)) (node (lf 130306960629957) (lf 14966423564) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 115458116829196) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 1135007169977434156) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1062972119015325738) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 819754099167117364) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475188) (lf 9150485879449511854132) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369941) (lf 1004423677678944344) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 134151425392676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813389) (lf 9150395787665754980368) (lf 10805813389) (lf 10805813389)) (node (lf 113812943986823) (lf 7896125307828606435400) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547813) (lf 108860778528776) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 120957688315946) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 990899677141106756) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 1117024657037197336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 1004421474092253204) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723048) (lf 6567779561946705330196) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112710479093899) (lf 102265520603160) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622741) (lf 1117002666804314156) (lf 12416622741) (lf 12416622741)) (node (lf 66526426882121) (lf 1004413779926663224) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 11006165028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 98966516703364) (lf 963872585778118714) (lf 98966516703364) (lf 98966516703364)) (node (lf 9224227823600260169882) (lf 900819985864589366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763637916) (lf 6051198663690790535176) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105567) (lf 11408850982) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 95660598984728) (lf 1826977) (lf 1826977)) (node (lf 48933166948361) (lf 963882476215369804) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121098345) (lf 8707529812508821061644) (lf 8121098345) (lf 8121098345)) (node (lf 3260709) (lf 828760194950823986) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 120960775323736) (lf 4765048839)) (node (lf 1433647) (lf 981870486714056732) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1004413778584485924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 990873288056291348) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 819744752848519196) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 1117010363385823276) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776150) (lf 1004418178778546244) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410180837560) (lf 7305712384087305895972) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48929945329673) (lf 131952334995520) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 102260219052090) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 8707601867903835865096) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 990899676335603750) (lf 1056893) (lf 1056893))) (node (node (lf 4362346521) (lf 900818886352863256) (lf 4362346521) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 1135024762163740756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 990868890009780236) (lf 16040943787) (lf 16040943787)) (node (lf 3506485) (lf 7748515317645549535288) (lf 3506485) (lf 3506485)))) (node (node (node (lf 109960357789828) (lf 3252619) (lf 1062968266563846232) (lf 109960357789828)) (node (lf 92487031319406406334308386) (lf 1116978477548601372) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076821) (lf 122608700391462) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664576181) (lf 8707691946493453205524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940489) (lf 112163272884268) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 981880382318870574) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 1004423676739420234) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 7969876235535350530084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 119857706909780) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 1135019264605519936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 7748434226463977652232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1099008059235991590) (lf 3293443) (lf 3293443))) (node (node (lf 3557072901) (lf 112155286831128) (lf 3557072901) (lf 3557072901)) (node (lf 59928551710789) (lf 882810539452432392) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 7969822179145682452492) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 129754720993336) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 972878681561825336) (lf 155653)) (node (lf 125355399856260) (lf 131948912050200) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625468997) (lf 1062972116733624328) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091597) (lf 107761535320076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 100617462112403) (lf 918829986595848236) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 122609640030246) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 8117450179329202356244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 119857706909740) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 9150422829054728552500) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 14967046232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 108862657576996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 1117010366271782998) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 119852807913536) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 101164197019656) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 7231952432688632627242) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3227987) (lf 129755526299716) (lf 1597587)) (node (lf 7046733833) (lf 117653516222488) (lf 7046733833) (lf 7046733833)) (node (lf 990904631520952460) (lf 1062954524816015372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 134149814779916) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740957921293) (lf 89619861864464) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 113254932676652) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 1004411580500721714) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 9002956945263654748180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 100066497396790) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 9150503893848021368884) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 134153237332072) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549853) (lf 8707836070477622345764) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345229) (lf 1116971880478670864) (lf 14832345229) (lf 14832345229)) (node (lf 7896134315035445444742) (lf 963880277192114248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 972870984980430890) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 118760544075846) (lf 13221568645)) (node (lf 1053944579064422562) (lf 918820090991181852) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 122606552662052) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 7748371182666264117268) (lf 7852679251) (lf 7852679251))) (node (node (lf 7526974222789667537028) (lf 112163272884248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148056213) (lf 1080976068271767596) (lf 12148056213) (lf 12148056213)) (node (lf 5973385241) (lf 1004418177973239864) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554745) (lf 1098968476816818212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 112155286831139) (lf 5838921751) (lf 5838921751)) (node (lf 12483723420) (lf 1080963973643763766) (lf 12483723420) (lf 12483723420)) (node (lf 193522637176920) (lf 7748299118475156291592) (lf 193522637176920) (lf 193522637176920)) (node (lf 2056383) (lf 1098971775351734310) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 112155286667288) (lf 1237135) (lf 1237135)) (node (lf 110514274869385) (lf 8855401037858544992332) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 9002893911361545863218) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 134155183489116) (lf 13355901063)) (node (lf 16174669969) (lf 9150485866255372320796) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369477) (lf 972882533879054372) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 7231925398996240449556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 981874339434151964) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974287311026) (lf 9150395804158429397038) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 51133398278219) (lf 1098986074036666436) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 8707664933691781955620) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 1117002671837872200) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 9150566947541339553850) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9127116808) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 14496235558) (lf 1056881) (lf 1056881))) (node (node (lf 10805813393) (lf 100059853537304) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 1135039055815114836) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 93467883945996) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 9002893914660080746552) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 9003002001051137835064) (lf 1138821)) (node (lf 6912598055) (lf 109956800512024) (lf 6912598055) (lf 6912598055)) (node (lf 12249124504285601153036) (lf 1004392886252634124) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080994218402152652) (lf 108861046964236) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 981883680853491756) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 1004403883382341674) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980596) (lf 108861583835156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570256915) (lf 810743601377476654) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 963869282075672628) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369947) (lf 15839518828) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025498824900700) (lf 111061680865316) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 85837127537679366701088780) (lf 819734300642705424) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1080981565829988416) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8707691939896383438856) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 828755796904312874) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 945863680867319876) (lf 1409359877)) (node (lf 1400875) (lf 138546787287064) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1004392886789505044) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040714415) (lf 990868890815528972) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 1134996725959720976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025331) (lf 131948912050220) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 1004418177570586674) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 9003001981259928535060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801187861) (lf 963870386754863158) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824091) (lf 963869282075836468) (lf 12550824091) (lf 12550824091)) (node (lf 121510733389981) (lf 630578717172793352) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 1062939679261524004) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 1116971880478834704) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 9150548940839411433544) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1098953083654569992) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 1098971775352242218) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 118760812511306) (lf 11074183301)) (node (lf 24741897609229) (lf 810733699129049116) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 1004400584444756004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 8707601874500905631764) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379332) (lf 117660831105048) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9002839869819446395028) (lf 1135020364117164076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 990896933730746424) (lf 8120901705) (lf 8120901705)) (node (lf 136905641107641) (lf 93469494558756) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429642887) (lf 113262784528448) (lf 14429642887) (lf 14429642887)) (node (lf 16912908444) (lf 900819986669961270) (lf 16912908444) (lf 16912908444)) (node (lf 193522637144096) (lf 6789140484234552836104) (lf 193522637144096) (lf 193522637144096)) (node (lf 1958111) (lf 972878680487821350) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 119852807585816) (lf 1826959) (lf 1826959)) (node (lf 110514207752328) (lf 9298239989218691383372) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255266891) (lf 738667311682322444) (lf 8255266891) (lf 8255266891)) (node (lf 3506477) (lf 11946229810) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899086345) (lf 3457393) (lf 8117540285406610391122) (lf 4899086345)) (node (lf 16107552912) (lf 8855355975473992138780) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045651) (lf 105014367158308) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 801722104512135188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 100066497314860) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 837765193840148526) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1004421477447696454) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 8117396144929766834212) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 1080976068271767619) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1117002666804314176) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 6789167505832317108232) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 990910671452045350) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 1116992771199516696) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 122608834625599) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722466349) (lf 97865930522636) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473723) (lf 111063023042616) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 111063828348996) (lf 1138823)) (node (lf 3825524773) (lf 1135017065582231576) (lf 3825524773) (lf 3825524773)) (node (lf 130306960629963) (lf 860288693293219852) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 7969903243938975268876) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 100061195714604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748167) (lf 1004421475568648234) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 120956211920916) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 95668451049518) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 7600959377255090946100) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605901) (lf 1004423677276291154) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599021) (lf 120957285662756) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361549) (lf 79170474704912) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821732469624815622) (lf 1135043453861691456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 7748515291257270468616) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 882798992432857130) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 972885278631592004) (lf 2483134469)) (node (lf 58827831877675) (lf 1135024762163740696) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405532717255) (lf 12819005460) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 9003074034455920082956) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136398098436) (lf 95668450738200) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 99517816152213) (lf 109956800512044) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 1004410481391730744) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 828752495148056612) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 107214866481210) (lf 85771907383428) (lf 85771907383428)) (node (lf 16845856923) (lf 9298276004821570879540) (lf 16845856923) (lf 16845856923)) (node (lf 121510666272924) (lf 76974940848136) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105595) (lf 828755793682972710) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 981870486713761816) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 9298239987019668127816) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 81373255860236) (lf 8121032807) (lf 8121032807)) (node (lf 3522847) (lf 7748461271151486107698) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 8117540281008563880010) (lf 2617319431)) (node (lf 1351104630041640972) (lf 918820090991345692) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 133605092909203) (lf 1004410480049553444) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 882786895388786708) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 138549404860440) (lf 5301723147) (lf 5301723147)) (node (lf 93694038668630720082395158) (lf 136347495596076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762043081) (lf 1099000916973879352) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812229816) (lf 9002776810074652622884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945346057) (lf 117660831105088) (lf 48929945346057) (lf 48929945346057)) (node (lf 516143) (lf 963870381587464246) (lf 516143) (lf 516143)) (node (lf 942183) (lf 7969732104954111623176) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 13153894438) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 95661806960664) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 981902372551442516) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 828739301008523276) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 1098976173398753330) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110510650499205) (lf 3178869) (lf 1098993765584797778) (lf 110510650499205)) (node (lf 32439284441139) (lf 963856087936303132) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 1099000915631702052) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 7969822183543728963604) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956877) (lf 109962102112300) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 963865983540789294) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 14966931530) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 7453367401470543560740) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 981897979403911246) (lf 12550643867) (lf 12550643867)) (node (lf 46734412161093) (lf 981896874993221696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 8707628889501600137224) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1098999263142838310) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 963872580610506776) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1004396184519131144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630434348) (lf 7453313345080875483148) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408193) (lf 9002920936257845018680) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 115461874925636) (lf 1204363)) (node (lf 7046897703) (lf 1080976068271767576) (lf 7046897703) (lf 7046897703)) (node (lf 121509793800333) (lf 1004418175020449804) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 118756651761676) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 102258876825644) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 1099000916034355242) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 7969939277134040809492) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 98966985769012) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475188) (lf 9298059832039456702516) (lf 136351858475188) (lf 136351858475188)) (node (lf 6241820701) (lf 118760074444888) (lf 6241820701) (lf 6241820701)) (node (lf 17249050861) (lf 8117513238520078680100) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832378013) (lf 819734301314039824) (lf 14832378013) (lf 14832378013)) (node (lf 127008023060679) (lf 8855355999663247949896) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 118756383326216) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 11409358890) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 8707854102468317904964) (lf 4630814725)) (node (lf 102816082649227) (lf 1135039055815114776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1004423673115541524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194349) (lf 6789140490831622602772) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 10939269144) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443187381) (lf 1135017065582231596) (lf 16443187381) (lf 16443187381)) (node (lf 48934106505241) (lf 12348547128) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943320) (lf 972867685371396132) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 12550840477) (lf 918834384642506806) (lf 12550840477) (lf 12550840477)) (node (lf 138553297830044) (lf 6567707497755597504520) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105535) (lf 972870983906312230) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 98959536521240) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 981896874993287244) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 738667307253137420) (lf 7584161865) (lf 7584161865)) (node (lf 3309861) (lf 8707691962986127622194) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 14496366680) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 1080949679992602652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 12819136548) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 1098959680723795988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 837759151358033948) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 1135024762163740716) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354006221000) (lf 1004421477313478724) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056315) (lf 97867541135396) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 131954482479168) (lf 48932092846101) (lf 48932092846101)) (node (lf 1441187619047669792) (lf 1116994970222854202) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 106994141370981130044981282) (lf 9002749773083725561864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 107759119400998) (lf 8658067521) (lf 8658067521))) (node (node (lf 270361) (lf 918833285130780696) (lf 270361) (lf 270361)) (node (lf 99740291179273090748661770) (lf 1080983764853276756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 76972793577484) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 7969876246530466807864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109960827576454) (lf 3375481) (lf 1098999263142936668) (lf 109960827576454)) (node (lf 92487031301390908245950482) (lf 1134992876326518812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 122608834625574) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 9002839851673342902292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715085) (lf 113260637044780) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 819754092523339828) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675210) (lf 1062972121162809418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 8117450188125295378468) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627467) (lf 136350381572180) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 113255335444544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 9002812823478508863496) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 6789203553321033809962) (lf 3326211) (lf 3326211))) (node (node (lf 6778429477) (lf 113254932676632) (lf 6778429477) (lf 6778429477)) (node (lf 42336231399437) (lf 9127321608) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 828739304229896204) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522881) (lf 134152767569976) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 8707836081472738623544) (lf 155659)) (node (lf 1026919682161262724) (lf 136347495432216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458639373) (lf 860268902083624972) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127590605) (lf 7969876222341210996748) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 1135002771930857516) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 122610042732582) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513076) (lf 882786897804951572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 131952334995500) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 900818886352961588) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 14765514844) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619436) (lf 891802893152731172) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944730714125) (lf 1135024764781297750) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 131948912214080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 7748461248061741924360) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 7305739408983605051434) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 134153572876356) (lf 7158066364012550996100)) (node (lf 7046897673) (lf 119852807913496) (lf 7046897673) (lf 7046897673)) (node (lf 1062962225558880396) (lf 1062972117002059788) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943791) (lf 8117540246923703418892) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143965709) (lf 107212047908880) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363446580124630417428) (lf 5637668908) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061571222) (lf 1004413779524010034) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 8707836061681529323540) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 107214598045750) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 9298077846437966217268) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718491165) (lf 1099008066416705644) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980484317) (lf 9002983975657512042532) (lf 16980484317) (lf 16980484317))) (node (node (lf 8117288054694580748428) (lf 918813494458548240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 981894675970031688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 972852293282758664) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 8707836073776157229098) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 13288407110) (lf 10000375941)) (node (lf 1053937981793255562) (lf 981870486713892892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026216531) (lf 860280998322323492) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 7969732111551181389844) (lf 7852679219) (lf 7852679219))) (node (node (lf 918813498284261508) (lf 10939432984) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443154597) (lf 1117004865827602476) (lf 16443154597) (lf 16443154597)) (node (lf 66526426865737) (lf 972878680487878712) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 6567806592340562624548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 112161125400640) (lf 12282159251) (lf 12282159251)) (node (lf 16912957620) (lf 1116992771199598646) (lf 16912957620) (lf 16912957620)) (node (lf 193520221224992) (lf 9002677715489687502856) (lf 193520221224992) (lf 193520221224992)) (node (lf 2023663) (lf 882806686598234150) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 113254932512792) (lf 1564823) (lf 1564823)) (node (lf 119310502125705) (lf 9150548943038434689100) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 7453223273088327909388) (lf 7315742795) (lf 7315742795)) (node (lf 3375405) (lf 9002902918560800620594) (lf 3375405) (lf 3375405)))) (node (node (node (lf 891795199122014343) (lf 3285391) (lf 15838576744) (lf 891795199122014343)) (node (lf 1425552) (lf 9298059818845317169180) (lf 1425552) (lf 1425552)) (node (lf 64327403610195) (lf 1004421475165995044) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867061) (lf 7305712375291212873748) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 1080953531236483100) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 819750793988456494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 1099000917779185732) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599019) (lf 7231952429390097743908) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107194376) (lf 927853684363739212) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 918844280247222336) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 990866690986524680) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 852006) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 900819985864507416) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 1135043453861691476) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792478765) (lf 7969759128750899150860) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359035) (lf 108863999754296) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1062950674377801784) (lf 1204357)) (node (lf 3691307015) (lf 963880277192015896) (lf 3691307015) (lf 3691307015)) (node (lf 121509793849541) (lf 122604942049292) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399416012) (lf 8117459182130410602508) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 1116991671687872556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12617969311018801217558) (lf 1004410480452206634) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1135043461982748852) (lf 8117459186528457113620) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570453523) (lf 819750800632234030) (lf 5570453523) (lf 5570453523)) (node (lf 4362543129) (lf 981883680853590068) (lf 4362543129) (lf 4362543129)) (node (lf 6241869853) (lf 16376127604) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245805) (lf 7969903257133114802212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875818004) (lf 79169132363792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47834058006599) (lf 1117010363385823296) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 9002839845076273135624) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8707691958588081111082) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 8707809066472044118084) (lf 2483101701)) (node (lf 32438747504683) (lf 981902372551442456) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 122605478920212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 8707854071681992327180) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 89620666875928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170917) (lf 136347495432236) (lf 12148170917) (lf 12148170917)) (node (lf 5973401685) (lf 1004421476105519154) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 1098959680724336660) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 1116992774085738550) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16845856947) (lf 981883680853753908) (lf 16845856947) (lf 16845856947)) (node (lf 139103053766813) (lf 6272523563778688778248) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 1098968476817358884) (lf 1056879) (lf 1056879))) (node (node (lf 516111) (lf 1134986279256752144) (lf 516111) (lf 516111)) (node (lf 48933166964805) (lf 9150566955237920948296) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904018630) (lf 6051198665889813790732) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408159) (lf 9003074050948594499626) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 120959835799626) (lf 13221666949)) (node (lf 59926403964965) (lf 9150395794262824747036) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 860288694903832612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 9002749779680795328532) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 119857706909720) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 117653516222508) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1004423675531460664) (lf 5973286937) (lf 5973286937)) (node (lf 141303956054201) (lf 7969759141945038684196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429905047) (lf 10939433024) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 9150485880549023481910) (lf 532543) (lf 532543)) (node (lf 843877) (lf 7231862342004387381256) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 990893079265738790) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 131948911886360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 972888033719779464) (lf 9298276018015710412876) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7181262891) (lf 8707601870102859120652) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4899151881) (lf 3482023) (lf 8707836095766389784658) (lf 4899151881)) (node (lf 16107552912) (lf 9150503880653881835548) (lf 16107552912) (lf 16107552912)) (node (lf 51132995624981) (lf 1062954526426628132) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 7231952420594004721684) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784716) (lf 102265520603180) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 900815587818078254) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 1004423676470984774) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 828752498369429540) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 1117004870861127756) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1135017065582231616) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7305676339897124077576) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 118754235842598) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351843) (lf 1135007169977434136) (lf 1351843) (lf 1351843)) (node (lf 8043708269824413548682) (lf 129757338239039) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792233005) (lf 8707664920497642422284) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506491) (lf 8117477220718175928376) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 7969903274725300846660) (lf 1204359)) (node (lf 2617548809) (lf 112155823800344) (lf 2617548809) (lf 2617548809)) (node (lf 121509793849485) (lf 1004410478438940684) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 8117477196528920117260) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 963870381587218476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 990896932791222314) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 9932963860) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 963865988708352046) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297269) (lf 900818887158333492) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605853) (lf 1062972121699680338) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 11006705700) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345243) (lf 810727103401459728) (lf 14832345243) (lf 14832345243)) (node (lf 118211393167559) (lf 7600977402648716738632) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 882780300735184904) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 108863060230186) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8707836088069808390212) (lf 4630618117)) (node (lf 58827831894059) (lf 1117012562409111576) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 14966489108) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 738671705299648532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 98966985670680) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702322573477) (lf 963880277192015916) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901719) (lf 1004411580903374904) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 882795691481808932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 98966516703378) (lf 918836589504331834) (lf 98966516703378) (lf 98966516703378)) (node (lf 102816351084699) (lf 837769590544482358) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 630578721601978376) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 882798990016725030) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1080949679992307736) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 9298276015816687157320) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 7969660049559096819724) (lf 7047274569) (lf 7047274569)) (node (lf 3178789) (lf 7969822200036403380274) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 8707854105766852788298) (lf 4764803079)) (node (lf 1351139264859291684) (lf 85767544635420) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 133605361344659) (lf 1004411579561197604) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 9932423188) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 89620667007004) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 138546787287084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 1004413780731969604) (lf 136354006221000) (lf 136354006221000)) (node (lf 1121531563521802424) (lf 6789203550022498926628) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31338296188949) (lf 119857706909760) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564859) (lf 981884780365381686) (lf 1564859) (lf 1564859)) (node (lf 843843) (lf 8117306057544056471560) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 945863679390810150) (lf 8658067577) (lf 8658067577))) (node (node (lf 270365) (lf 819754091852234776) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 1080981565829988436) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 9395552268) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 7453367412465659838520) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79174032212100) (lf 3277173) (lf 990910672257384536) (lf 79174032212100)) (node (lf 32439150206995) (lf 981870486714220572) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133264076869) (lf 122607492284454) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 8117396136133673811988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 109964249595948) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 981880382318706734) (lf 4362543159) (lf 4362543159)) (node (lf 120410684874907) (lf 1004418179181199434) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 107763145932836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 117658683621460) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115943860034904130) (lf 1080976068271767616) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 6789203534629336137736) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 129749620686886) (lf 3219847) (lf 3219847))) (node (node (lf 3557138469) (lf 1116994970222805016) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1004400582565707784) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 101164465455116) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440961) (lf 118759604551736) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 118760409858116) (lf 1335435)) (node (lf 7046750217) (lf 1117004865827602456) (lf 7046750217) (lf 7046750217)) (node (lf 130305886822541) (lf 972882532268441612) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 120955675049996) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 10939293740) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 102260219002924) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 860288695843356722) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 8117513229723985657876) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 107214463828020) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 918833285667848244) (lf 16644513974) (lf 16644513974)) (node (lf 8389369933) (lf 1099000919121363032) (lf 8389369933) (lf 8389369933)) (node (lf 17249050845) (lf 9002956954059747770404) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537312397) (lf 9150404794865009737744) (lf 10537312397) (lf 10537312397)) (node (lf 118210990497927) (lf 9150503904843137646664) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008066820014244) (lf 9127657480) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408153) (lf 129753781469226) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9003002007648207601732) (lf 9463472261)) (node (lf 129205167055019) (lf 1135043453861691416) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1062972117538930708) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248952557) (lf 7231862348601457147924) (lf 17248952557) (lf 17248952557))) (node (node (lf 112709673787525) (lf 13086752792) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 112155823800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 12819300408) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 990882084149313572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 1116994973108994106) (lf 3691192343) (lf 3691192343)) (node (lf 16980074677) (lf 927841584031465526) (lf 16980074677) (lf 16980074677)) (node (lf 1827035) (lf 6789068426640514777096) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 990885382684229670) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 100059182366744) (lf 1269903) (lf 1269903)) (node (lf 57730333745161) (lf 1080976068271833164) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032777) (lf 6272631652368769122316) (lf 8121032777) (lf 8121032777)) (node (lf 3326245) (lf 9002839868166017318962) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 129756868477016) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 7527172387765978988572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 14966620196) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 6789167512429386874900) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 89620667170844) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669463) (lf 1135026961187029036) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354006221000) (lf 1004423676336767044) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 7748434241857140441124) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 136352529055808) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 7527172404258653405242) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 765686706262556680) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 1098986069003108390) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 98961684070424) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 1117012562409111636) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1098955282677284876) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 8117450199120411656248) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109960827576452) (lf 3424633) (lf 1099008059235991656) (lf 109960827576452)) (node (lf 92487031319405306755432466) (lf 8855419025868775440412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 122609103093798) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 107762072190996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805715081) (lf 10939433004) (lf 10805715081) (lf 10805715081)) (node (lf 8120639543) (lf 819754093865517108) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 1099000918181838922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 882795693897973796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 136352529055828) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 981897974504865856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 7231952413996934955016) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 97867943788586) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 5637668888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59929625469003) (lf 14966390792) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127639757) (lf 8707691942095406694412) (lf 139104127639757) (lf 139104127639757)) (node (lf 3547567) (lf 8117513249515194957880) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 9002983986652628320312) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 138546787123224) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 1004384090159480844) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 8117450174931155845132) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 102816485367955) (lf 98960341893164) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 122610311200806) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 8707745989688981749780) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422740499) (lf 136350381572140) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 918833285130879028) (lf 3825639449) (lf 3825639449)) (node (lf 6241869909) (lf 14967079004) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619420) (lf 8707755005684329529380) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 18143888187405) (lf 1080983768276009050) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 136347495596096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 7969822176946659196936) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 101166478721066) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3293523) (lf 7969939303522319876164) (lf 1089541)) (node (lf 1333096278577676296) (lf 131948912214040) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1062970472097464460) (lf 1098983321835044876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 972854492306014220) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 918823943845543952) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622771) (lf 117653516058668) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061472918) (lf 12819251250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 9002983966861419020308) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 927841589735833654) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 927840484922605620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105181121517887267174711324) (lf 5460866824533992112136) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445872513900345131228) (lf 990882084955062308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 963849490866536464) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 1117002666804412488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 990866691792273416) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 990885383489945642) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 129755660517446) (lf 11074117765)) (node (lf 1053944578863022218) (lf 1134992876326191132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 1004396186398179364) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 8117306064141126238228) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379338) (lf 13086916632) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443154581) (lf 1135019264605519916) (lf 16443154581) (lf 16443154581)) (node (lf 48933972287513) (lf 972882535221231672) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956283609) (lf 6789167521225479897124) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 112163272884288) (lf 14429642899) (lf 14429642899)) (node (lf 138550948823196) (lf 1135007169977516086) (lf 138550948823196) (lf 138550948823196)) (node (lf 1585337443753328672) (lf 6272631650169745866760) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2023647) (lf 891813885987192870) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 5637505048) (lf 1826967) (lf 1826967)) (node (lf 119310502109321) (lf 9298140910026889052236) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 90169349013516) (lf 7315742763) (lf 7315742763)) (node (lf 3391789) (lf 118759201898546) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3375473) (lf 16375513192) (lf 1122313)) (node (lf 1966254) (lf 918820091528314908) (lf 1966254) (lf 1966254)) (node (lf 48933972369429) (lf 990896932388569124) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 97866467393556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974287310998) (lf 819750795330633774) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12765696388745191309338) (lf 14966898758) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599003) (lf 101166076067876) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 112155823800355) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 109956800512064) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1062924286098194440) (lf 1925351) (lf 1925351)) (node (lf 1056833) (lf 15838576678) (lf 1056833) (lf 1056833))) (node (node (lf 319523) (lf 918834384642424856) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 9298276025712291807322) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 765688909446594572) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 7969885253729721565240) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 9003074058645175894072) (lf 1335429)) (node (lf 6912663591) (lf 981894675969933336) (lf 6912663591) (lf 6912663591)) (node (lf 130305886871749) (lf 860280996711710732) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 891789699013197836) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 100059853537324) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713788950) (lf 12819185706) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 9002902902068126203924) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 95668450885678) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 1116991671687970868) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 16376389748) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599029) (lf 8707773020082839044132) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875817996) (lf 79170474541072) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834057990151) (lf 1117024657037197376) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 7305793433487435923464) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 9002839863767970807850) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 9002956971651933814852) (lf 4630585349)) (node (lf 58827026571307) (lf 1080981565829988376) (lf 58827026571307) (lf 58827026571307)) (node (lf 1504262753983479822) (lf 1004403881905946644) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 62129856946281) (lf 1062926485121990668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000834017453136398098442) (lf 10939105304) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12148170901) (lf 138546787123244) (lf 12148170901) (lf 12148170901)) (node (lf 66526426882133) (lf 1062972119552196658) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393833) (lf 765702099425345572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371454885892) (lf 1135007172595253302) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550758555) (lf 1116991671688134708) (lf 12550758555) (lf 12550758555)) (node (lf 139103053652125) (lf 6789032397843495747592) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007735) (lf 9003074047650059616292) (lf 1007735) (lf 1007735))) (node (node (lf 10551816850932691550222) (lf 85766202163224) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 57729259987013) (lf 9298140907827865796680) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 6789068428839538032652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 7231952437086679138354) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13556842570) (lf 13221798021)) (node (lf 59926403964941) (lf 819740899725983772) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 1004403882979688484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 765693303332323348) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 136350381572120) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 119852807913516) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 105015709335608) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315284696) (lf 8117333094534983532580) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 963870385950048390) (lf 13086916672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 918834385179476022) (lf 516155) (lf 516155)) (node (lf 876645) (lf 7305649318299359805448) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 101162049536038) (lf 1827007) (lf 1827007))) (node (node (lf 2214830105) (lf 136347495268376) (lf 2214830105) (lf 2214830105)) (node (lf 118760746303624) (lf 981897974504915022) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040960235) (lf 9002749775282748817420) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 8707809056576439468082) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 9002984000946279481426) (lf 79791760533807327459983364)) (node (lf 1966224) (lf 9298077833243826683932) (lf 1966224) (lf 1966224)) (node (lf 64327135158341) (lf 1062972118612672548) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 101165002326036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784712) (lf 10939269164) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655861) (lf 918829986595995694) (lf 3825655861) (lf 3825655861)) (node (lf 121510733373595) (lf 1099000917913403462) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 8707691955289546227748) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 1135019264605519907) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 112155823800384) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 93467615510536) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 1062968266563715110) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1400995) (lf 102258876825624) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1004392885984198664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 7231952416195958210572) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 909828286778523704) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 8117477227315245695044) (lf 1335431)) (node (lf 7046750245) (lf 963882476215304216) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 909832137485139980) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 8707773006888699510796) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1080963973643681836) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1004423674591936554) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 129752305074196) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 8043681235024925491252) (lf 12416630964) (lf 12416630964)) (node (lf 6241820749) (lf 1099000918718709842) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 129753378816036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805813397) (lf 8043591143241168617488) (lf 10805813397) (lf 10805813397)) (node (lf 127007486189767) (lf 918844280784126024) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 891806191687614506) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 9002983993249698086980) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1135026961187029016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 1004418175557320724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723052) (lf 6272631656766815633428) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112709673787531) (lf 100066497314840) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622757) (lf 1080973869248479276) (lf 12416622757) (lf 12416622757)) (node (lf 5973401625) (lf 909832140437930040) (lf 5973401625) (lf 5973401625)) (node (lf 66528305946681) (lf 891802890870767652) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 98966046916740) (lf 927843788759089210) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260044443) (lf 837769591886659638) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763637916) (lf 8707493781512778776584) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 891806189405683750) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1134992876326060056) (lf 1564833) (lf 1564833)) (node (lf 57730333745221) (lf 927853679062138956) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 8117234002149041668108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 8117396152626348228658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 120960372670546) (lf 4764852231)) (node (lf 1351139264859291660) (lf 963856087936139292) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1089990970954113218) (lf 909832139095752740) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 945837291111497748) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 981902372551442476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564376776) (lf 14966882372) (lf 14564376776) (lf 14564376776)) (node (lf 1153058410315055288) (lf 7231925407792333471780) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31337759285257) (lf 119859854393408) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 1135007169977679926) (lf 1564855) (lf 1564855)) (node (lf 843811) (lf 738665112659066888) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 972885277557686310) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 98960341893144) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 1117010363385823316) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 972854491231862796) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 107764488110136) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900799099506311300) (lf 3309941) (lf 9003002018643323879512) (lf 900799099506311300)) (node (lf 63225878454323) (lf 1080949679992766492) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672078421) (lf 122607894986790) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641320629) (lf 828743702276407316) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88520417976457) (lf 112161125400620) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 7527172397661583638574) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 1004421477716131914) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 7748515306650433257508) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 117660831105108) (lf 12550627475) (lf 12550627475)) (node (lf 97926090784102505085681668) (lf 1117004865827602496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 97865662087176) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 134148204068902) (lf 3285391) (lf 3285391))) (node (node (lf 3020201989) (lf 109955995140120) (lf 3020201989) (lf 3020201989)) (node (lf 51132458688581) (lf 1004403881100640264) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623227781164) (lf 7748461250260765179916) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3473729) (lf 12348883000) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597579) (lf 3440975) (lf 120959433146436) (lf 1597579)) (node (lf 3825508361) (lf 1135019264605519896) (lf 3825508361) (lf 3825508361)) (node (lf 130306960629901) (lf 990896930777956364) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 9396092940) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 117658683621443) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 109955995140140) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1004403883919212594) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 945837292588253204) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 927840490224205876) (lf 14161436819) (lf 14161436819)) (node (lf 16644513972) (lf 7896125296833490157620) (lf 16644513972) (lf 16644513972)) (node (lf 6241755165) (lf 1062972122370768988) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527069) (lf 8117540260117842952228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 837748701165731856) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 9298077857433082495048) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 134151828045866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 1062957271447568452) (lf 10000343173)) (node (lf 129204361715851) (lf 85766202294300) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 1098983322371915796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 7305649324896429572116) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112710479126669) (lf 109964249595928) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025317) (lf 963882476215304236) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 14966784056) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 90166933110820) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 1135009371618508858) (lf 5838675991) (lf 5838675991)) (node (lf 16980074653) (lf 100061195796534) (lf 16980074653) (lf 16980074653)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 93465468026918) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 4295327768) (lf 1564827) (lf 1564827)) (node (lf 12101532535098123534344) (lf 1117004865827668044) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820872) (lf 6567779557548658819084) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424553) (lf 107764085456946) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 134154915053656) (lf 13355786375)) (node (lf 16040452267) (lf 900805693018800156) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 945860936114782244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 765693307493105684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 107212853215260) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418967) (lf 1135039055815114796) (lf 135801968418967) (lf 135801968418967)) (node (lf 16644776136) (lf 107764958167108) (lf 16644776136) (lf 16644776136)) (node (lf 8389615675) (lf 7969795170742057713700) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054144109948558278664) (lf 138549404860480) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1441222253865320480) (lf 927843783457488954) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925349) (lf 828737101985267720) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 13288128550) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 963869282075574296) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 1135026961187029076) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 6789167508031340363788) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 882806689014251576) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406267060242) (lf 9298140883638609985564) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327403610133) (lf 1564710) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 7748515297854340235284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 720655664502898824) (lf 117658683621420) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 7896026217641687826484) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 14966997074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558109) (lf 8707745998485074772004) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698373275) (lf 138549404860500) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 1117005965339246656) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 7305739390291907379208) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 801734199140040746) (lf 3326217) (lf 3326217))) (node (node (lf 98967120789636) (lf 117653516058648) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458688525) (lf 1004421473286946824) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091621) (lf 9002839847275296391180) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 8707809059874974351416) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p29067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38260f78e08a1fb166487e420583da0812851c53f214542b61ab90aca12301348485183834204d28c0c16122ff210c3cfc87f0f3d45f628c8b2e8f5b1eb40d7517b80720dea3dfc87f0f7d20c642488308fbb21fc3ee5179a13e09ea8bbd1710cdd45d6337917386f645c640388769cb7040c5a24e579cae396a42cc59310b145be2fc85ff0af145b60be813881cb0394070802486f70d841bd516b8022158c10151698ece151a7aad1550c7d3a6e74d846508fe11ec73f4e9b9d3611cc2378e809d373a6c243902693cb3d5418689e49eab27dc17d8b3888b70dbc22d4e57a2d2395c2438f54a2d311cc2378e52a2cf146c8a451658aba080a8b1c473205140ae2438473205545860be80d90399457e3af84c10a3645448aec1d522b7212c0c687a98ffa1ea28a4c1e1229145660b686e122af110c2724f1b9e363bdc71e846d1df50e1e021838689ab14fc26a51558c3a186c2bc5153908621f643f887ca2a3075428d8546a29f0c4c17e830f13c54536189830f117944762cd911c9ed33a2481b8467205d3d76755903d08e241c25a2c361007204b4891837a88b7196422d49eb968a27aa72dce5b1ed211c47ae445b823e116a4d5ca2900d226aa8a5c95d061a23428a4c7670a8e4344343514786da177c2bc50a78092429a1c4c40d07112d1618682fb16894516027838893d727ac17a8a04a287004400c8074a283005403a513f8a7e136289ec53d0a7e115a13dc1eb04f544ee1b7811508b53c6e78d8e4308d2391a78dc48308e23c6a864c76b219144e61b7845a93cb279417a89f6a26f16541015135807e01e2716c2e7029201e270ac0cf04b938262ef809b048d381e3aa86650e0d380631486250af10dde1b08376847307a404282388f87093c3e14b019602380470383f91c5938065808e0107ee3822700c3fd1603385c70a84031c010bc61789135226e2bec1888b00a26f0bdc17f8b0ea26b0bc44f089d505f2275a899c04b026144c639e87330dad44be1aa864b0c9e0ce281dc3ff07f640ea896c0352257161c1be47c3880e161c2e3836103d2021401a82390f860df2403c83d100d08162cd804f040944a62cc86848f2f20f43cb41ff808e07fa893c5910e421a12179c72305e544961b08405031242a4862912390121e663f78798a2431cfc399911f8b2a18fa88ec04f0405446e2b385690de944662af85610de9445e095818ca22b1d0c39f873d05d2070c13051138982151a888c7570dba179c28987090c6e443e444888b10d10d7e3ac834d03c20d7a886c6170bd218da885c75b06b944263b18548a1fb07b416490fca20f425c3da510581961da43a8510386d6150429f83a8812b098404a80e907dd440604482368fa7220c3e950ff83da0af487ec04b040943ee06f80fea1f3047c22f42d586a20b523bec77d100143de25684b7142941fe1a6907ea1eb00bc1bc50f386d6018407483a8a1e312b425b8a2aa1df40742038e1aa1db02441f650eb82ea05c41f650e98a7e1844012816f0399439e3f887cd91261f32872c1b7039203fa871c5490316438642087a391161e8a065c6e50dc615e2063c0c70016032a86ec09107dd404e870902321ba404a870d0e107f60fe471050e1a0a2101c70850df82d6139a86ec40107f2380a21dc54101d210ea86dc09107e1436686c9023080a388286cc4030812380a86bce1d20c2101c80f50d583c241fc869c54921a31fe4423c849108d433e0238202a19b1b840b68324a1970d5437890c98c361d42863c53d06aa1bcc3a8485d8ab621742fa50c5853a121c081812e910b0c3417d8b3a8727169c02c83928efb22143be50c3833a04c236cc6e90ea11b5636c87350da943063b58726a17f20ac449879aa17b1c0420485f490bb2174441884ca1771c042428670a1730794019825103f942de01e80f9018942d619781cca1670de42fa90b19006217e43c885ea15f066407b80c0a15715942af82448f8742ac3e147778eee21d433850ad8d5205341724813902642ae44187fea153162c01c848706f9429e20d8388a14b163415181fca1471aa40a684a48f2b07540d785470f56224c41f478190ca1e522fbc81311061e0209cc6e709fd04d609c800d026901f604780c080f701f4004807a8be70db4851454f8bee153c2f950a38bbe026c1f750a1858a0adc73d41118222043c0e6509f8fa6220c439443b8c5610ea1c1c369070542760318024a137150421d50999106204a405c36907111dce3b9880a903321b440c509186d2424284bc8830f8542560f69094904b1ddc412485988320e223bac77510b1425616181fe904707b415e81fe902b205443c8822a1270da41c350918b2e0e22847c1ed03fd080e0f68202840f07b4103508d81e2422e422878d90da1e32844c1e301760692308c14702960092306c6110abe1832843c149028a0092842c6e702ea13fa841c53d07be10ea0d6c1ad03561b7c19387090d1b1f9444988868d0f0d341af42f38d1a158434342f1a1060bc418582f313c50bc68418b4505e22812841c30505da0c0c4f55081898613042568a309fdb42047ee83fb1fd942061ff84051fa92f1650e84b717893fc60b8817507e136b66d68ff1080e3f526d6c40107f63f82693c48108d24002014d0811a4e00a40168dac9a4f420469c80331a4d42060158031006e34a283fc1e106b9) (ReplayFast.packedGroup 6 0x194c3a851cf8c32096a8e6c04b040d472e3fc88470a95472606780eca38f1d1413051c58a421d642a451c382d21b7c19351c18baa090a8dfc1db236946f63ad91bb8d0e1c248dcc8750fe546de1168326a32b20bc24850d383c2434a845d1950c6d2cce2a5917f02c51ef63de88089663422c2a54b238f9a1e2a58cc6e107aa139a587c35d2326058a581d08705cd2b8e3798502951b050c2484a4d8d0e467c07649e18bce1d5c292816b0dba0f543848b3109cd26663d187ac911f1ea444740f193c22ccc3b58b191646180c526833f0a5e2c3c54681e123361fe43c78ae3133203c404f82510496109c7048f9c95c72a345818263017e2b8c8db822d1f3a378e1288de29bcb05b43708326965f37941288fa496472cbc59151b78486090470485fb0172109a8dac7590a3a17b48d9d12d0a9146c62c98380a35f1d6c34351ad8e4a18fa8d5c595040146a60ba8500a34f06f407f51a582d6145436e84e696631fbc44649e196622c3c3b281e10d0e1fe44238b0f03c22cc43b289e10a9542be1ef843a83571b7c8578617045a219c3e687e50356096a0d6c6df0e1206b444387cd04b5444e093818c93c3444c4f051a383a646463b2868681e303c403489e096332ccc5978b232322180c58c82652343188431f519184de2c665998a4d151a2cbc591852f067e2c0c0f180bf1632180c213842b1c1208141318ae3045a3b2a58ccb0f03c22a343b386870fe21f343fc88471662468407f91a323222c628d1cb0f00e6278418f908f061a3b9a8d0c0cd01ba2b8c30b822d04b5467e3c787f8a33b07843b386870fe61f1c12982550812434a597cb0f03c2434c28b8b2ea32346442a5519b8ece1a1a8ccc041040d4386870818ea1a71d9c8698686a32f05a40c74a4d949a465c28d8b2ea32f278459784c322922c3a438c7fb10e11e760c687a30f3946568be854aa3271e843fc5191897e2cba0d5c1ab064d455e0b586dd22ad463e2a4917d908e21ba8b0c61904b91e4607787910c71453e4128804a29b0fec77a4b33966627828a5c547225b1c24895c87510812cce5998b0ea24b02fc0d24b33966645f43ad81d9061a0d743fc884722491ec640387b0a24b45a4889c4c3165d4436049809b2135016e02d805d03991de63bc87b0a11b42348c447918f2221c2885c61f087944060098074a1eb162c8ba455b90ca156a871c61f0c7d4366020908ea1af1d6486ac5210a8d43264238546a18b047c32c8292a1670d848594e2d86ae38b285ec1d521c502561b680949ed33a6c7b450bb8ebe444a857c757221942962c290baa077161485e4e15869a43524f5d0d921ad226e29e91609133100481d4897880e44b244ac6e52191224e8a6914a87130db41c4488b86a63852444d14f13d5220e1a6910a90ff0d84895487986c243d2436c039224921262e69100907b00dc8524839807a42ba3fec0392189096e1a9825a846f07a411b42d786a20b5a12ec35304b90f6e1b283da85a70d4416941fd83ca07f213fc1eb04fd09f60f5827c84f307ac13c435d869a0d721adc34d06b50de61b0837886eb0d841ba437d86c20df2225c36708950e461b1839088930d9c22447af8ffa1eba3fdc7fd0ff51f8e3fe87e28f231ff43c841af909206ba3d3c8490f4d1fbe42488388f1f21243c747a190921e82003c7ef000d1ef63f787bc8f131fbc3c4477f8fde1dfa3ebc7ef0fad1de641e87788f0f20f43c34827907a209a435c86d10d51f4643687d08f9321b43e447c190da1f02417c87f105d204643f881090eb222c4444837911620da3f3c88b0fcd1f1e44587c690a3224c428477b91261dea41ac893106920ae449882a9037224c40d47e591261f923edc8930fb5219643288749077219441d478390f21e0a426c88310991dc644187709043220c410473191361cc2448c8950e61215644c873090a7225c398485191221cc22adc8510ab5213e427855a909b21342ad47b390aa156a3d8c8530ab506be3d881ae8f5f1ecc0d747ab8f5e06ba3bdc7ab035d001e3bd80068ef31de400347718ee2001a8c6c42b07e1462e026880a864b0d3c1924327869e0c9a1ecc36507b10f761b283dc889b0d9c226485986d221628b6c53d22d945a60f09168870f0da41c341398a7a04e2853c369214d45161b49144a28f07bc8a341ff83da07fa8c4c1df2211461e3b3907ea1d70db487550ed86da43b287cc65921f1436e1b690daa1530d8485450b98b1242e2866c34f219943761b690dc87270d8c1c950858a5a4212411c04b104509861ac8260840307b4100443f8a8210fa120c1ef048109160f78244848707bc121438586d20e1227dc53d09f50e061b4838087e70db41f943ed86da0fb21f5c36d07d510e62a08438886f150421b443d8a8210f2171c35705c50b9e1ab82e685d30d5c174445786de115a19cc3550671091e0f78246851b07c4146429183e20a4222fc36f08bd11661b78458874f0dac1d344a98a7e12a2253c53f094d129629f84a485c30d5c17042e586ae0b9214ac1f105290a3e0f8828e852707c4149424983de09221d4c36b07510e961b583a487430dac1d043a386d60e8a1f7c36d07dd0fc61b683f088bb0dbc22e44a18a7e1282251c53f0945420e30f90828a0714f428144ff8a7a13fa27ec53d09f9140629e85009fe30db47f851858b2a433a89ec36f2279)) (q (ReplayFast.packedGroup 6 0xbce15d86cb05e50b460e991d88463040c2c7803b06c231fc0f3835506b21914168883d18020834107820915d608c4119877885a3191408187b50f761ee43e98797100e219413d827d0ffa04b41bd837d0ce219bc16782d10646073c26885250eaa063c35f887d0f4930061aa835706b22cdc573822d15252d86086864708992be695188549103164434548158ba6183a3fdcc7f06b2085c60082648e9f1fec440428f84fa1f5c3d94249822a04ca044cc2119c630241248089056231c2146c877100e42a2044cc212512338c6508c0904920a5c6288089255a30a41aa8357052a0034080801b18be11bc321828d255619ba146c03908de21dc3cb8807025e42a40c183f5019102269448c5f08de190c14b83610ade4aa4622828d18da0a3c04488150ce221cc410844d09c2436c62b85cd0e9d20569448c5f0c8611bc2b792a9188a2be4044c3f5083e105c6338c5701121734271844d102a0f7257cc6f725851d3e63f81e7109a1694635428d851a0a3e624828e851b0a34147c2af18510a362b7928918be11bc3218297051e21dc33886f705190a3e3218d22851b0d54380929518cd0926944835506ae0d641469209051e006c2b7864f049231141a28c5f18a230a4238874306aa1d3c39d83590686068c8428c670e4e4a7c62b84e316c22be41168ace9a47201c69183f52151348e2388827100e113485484e107f2436c62b4ce3855a499a650cca10afe162c66f4ca1984232842c08d230b020d541ab864f051e0ad46354ca184e2314465082b519c53086610929aa583003400d80c498434b046108c0198fe085407c8c00a58b084c63f52c38ac215bc30752a986aa0d6495452c1842e31fa94fc417253d40ee2e3903aa57f138c1ee52bd82b604b260bcc0f254e305a955c6ad25554aee3269138a57319342bc4c4982060414624928918bd1df63be837aa56f159c30752b58012080a959d2b30b06160462852b399be163c63552b183420d22957c34101914ab61aa835702260a52955c35711120c746264e5b890e396a93dc7210d1532861aa835719c649ec65052a9811e0922953c35506b2177c04d8248a467171c4264bc5978a48cc50b52a586ae22225e2c489096a2f12950c009101520962bf829d25412036412880ca547035c0d742f993160be44c652a18c8a4a4a94fc5d321b54a762c9880aa5370d64132529980be01e294bc05f074d4a560d18348a5271acc23f866ea523165c85347a18f420582947c63f04cd4a3620e880aa5170d0451f528986aa0d5c943c11f0cb20a521c2c04307094a16024880aa50710741c252818b32080a93ac35506b249d293fc2430482157c0058202a4fb0d541ac91c0a4f7193c1475279810a02c293bc355068949d60478240a4e7165c1c352718c8e0434225526f822a04da936c59724d70f1c1c3526983fa19bc43287b8a4cf0d541ab828f051a15840068206a4cb191433752638e420d12930c04124bf16641035243897a490a92ec34f0dbe21423edc7db0fe1496e0ee8a4ca4b31fec398525788a612a2329c6570ca5495636f8708a4a7101c740509d839a047484e479b8d2204fc0ed81610f3620ac928c49107160f2a927c17f0de613fa926c0d901b600928cfd19f06b9492e35382e8a4931d642858548a48f14241ea904ca3af077c8eb52458d2e050c16b5243827e1a4424752418b1e0dea3f1c7e3109548fe843802505060b9291ec1d502d61434870d0e10a8d48ee17f813d0d260b5a91ad235201a1adc83e52358d661ae4807522da45a28a425f8a10941b48d45064a47948a2b742868a46948b142c2908a44a46b133491a5239829a12a2599c1db166526de28589b6a46f1b748d94bab83b6058a506d2371756133c5065237896a12dc5085235899612cc5184a95827a04fc54a50558ace091a80bcb011132405c2039054a467133c5e2411d823a04640e643bf8b760efa918c51d0a3e142453f522f899a130c5d3522d89961304505522b8a3a147c28b8a7a82cb1d8c0b252298ebe076c2678b32a44f1d6c36e8513237548961aa817303994786073861f23c1488e28c84c3229148863b185e90dba142c38451ed848a188c8f6521f8c5603a421e521da2e219aa90dc2b32399065e0cb8110a433053c0e64687a4321a1a8cdc1e1045a1b840b6919b064e48663f387f2a42f1754122425ba1ce096a90ac1e12335445e0b58511222d484e01e80c08f571eac3cf815ca4231774123520f8dba1c22536c5210a3a29b2906c14505c1482e13990cca40b14640ed9204a413044c1465207829a129a902c4c30a8e480e8958706835b08b40d651b38eb246ca900c36f06da13f28cac3e502fa140240fd195103d2d8e36f86dd16c5223e447818ea3ff011406051fd806a0de405691fb8f1220228fcc111026d47de01f805b004947d602d8074a3e744ac2a351f180860e0a8f7c79f0fea0d728f6c5df213547ae2d583a682cb0754261812702ca45428f4c6030c7d479e01f8136a3cb166410051e3a11e080400590aaa3c30e6421e51df9b3a354410b8d628317049c0c551dd906e21028edc7ef09cd4766343818f0f4e1fe28ebc0d101d905c63de837a82df05bc0b88024a3ab13942328702a277193489d4791906e2072035c5bb00d61e420b2d17f02c9218e2fa878910c5474e3508750a3a30f5430c842e8ca7) (ReplayFast.packedGroup 6 0x2084271844d021611240a081012132021c1ec8b610b8a201441d886510121e24255809f054a00fc293866b0cde1bfc14b8131030602ac06881df0a9620fc3bd8be925362fb2293c6b50a4e3172152cd0719ae11a420280351a1216041be87ff10422d8427185c50a7a0a942e483bb174917265fa8c03088a2fba152c38f1a0e214c66b84690ab2101401a8d090b020df43ff882109c611242268141010e2d84402883b10ca20243c484ab0e721d1c29e83ab0b9245d433586ff0d5e1b441758a25054a076c3d087d88d5f14f451a8521060e2ccc03480aa8b9312ac68486b10d6a1abc2ac84e3089a04045b0809f0a4e2fa42e445278a7a259c89981830a4e4a6c33284291641259e15982bd193d172e2d28c788b9317242e588551062138c224844d02824942429cd07071e342439c87470d9e214c66a8ce519b61acc23b896709c631a69648cd892cf14f45ee48538e8e0e3c39c86cf1a0e34244b388530d66340a429c0350b02321c96c88010eea31a442949679a12259c2d28c8892cf342468e83b7006a160464392d90ffe33f440087750ee61d1c39c86cf10a6347c4b3856921f2322425a8392a1f314fc2a087fb19dd347e68e853f0a7a345c676c4e3096a2f4a643c48108ea3472634c0350b0214f42a985a51912120496c8bdd100a142c96e485390a633f468e8475259214f468b8bb789c62f724b3c53f0a7a4b3a429c0350b0214f424092d9100a21944298bdd0a161434335867317ca29e432086450c860a5c19f8cab02260a4a429c4810b0214fc29e836f21f2045422f86410ade1584335866f0dee1c0414b91cd12ce0a6c65788531959259e2c08c6f18ca214e1db92cc888f14fc1d584dc888b165490d43d78b4a321a1c7c09f186a4c04429930519ba108c1fd80351a1216049658d13010e0d9429f853d0a8231a45dc8bbb176e259c1be8445088e0f5c3ff8771109a01441c78cec98d30fec9658d1318d214fc29e8ac108862afa634d0fd18d209441258d1f192e1644985530590a64b2c3a09305260e4c2467f530b8e4231c2984c46908814c1e1ff92cb0e8214f466c84e3088214645e3872119c22b0487e825118a54c1604f8422a2fb17543044cf9a2fa18da429d2cb013e33d467c8cd5080a11a44298cfb084614f45dd850b0e422f02429d2cb19ea33e466a8469080a027c2f1885308522af2980d30119e6341c9658cff26061184681530389c614f429f8bd31a12340c2458ce725de320410e8bfca60343f49368d0918ba4bfe1118bfc96c3138c5b04ced8b3e440c676485384a243f462c41fd8b1e07f235dc6bb10fa214a97ec4cf0a7e12dc5eb484b857e08022d3c7af109615121c8c0590b4e0e42946c0490b264a3297dc53f25f30f1c26b52f7827e076c25b875925eb46042a352f38abe091a978c05f22054bbe29f854125dd1dde3bb8804a56f157495b52ef80be0f0c1d1518b8b26462a976c3fb06f9013e0278206a5d70df43de81fca077093c81d4c05980a2022974c53d14f614345ef52e78a7a1504972c09b0bbe0fca971c64f05254b863918534a5bf1bdc29a52ad8dee4ab2396c53d0a820fb41f5800b0abe202a06ac72d0a91034e06980d50ee14b76432866aa5af14f496b52c58a7e14f496252db8a7e14f42a083a10746159c00983f2a5b310141be4a4d85761c9a51bc1df01a229324d9c9b30a1a148451b52d7944a14344d852d59396142c4e851cf81ae473a969c3c5251118e60ea86390a91096e06b861904b54b460b590bc8c7345f431c52cf822a117a966c5bf0c5a1822964c53f0a7a4b22965c64d22794b2608a8458a58f1ab426c52c586de43e295fc725255b068429a52ab8b2a4aa615b8200a547010489b529f8d5a44fa94dc5950586473294ac53d0a824a4e2e983eaa513017c1d1470b8eb21c2a933c691027e1d84188835d0fea1e7c417887d02c612441da86bea4c729ec8ddc50b14e9454e3ad86dd237526de28c86632176454c35e49b3936e26ca91cc76d0dad1b663b586d8a34f047489c41b18362469a904c57f2525476619082469ae7021c1ff92be9a93092c6b94d3b9a760a6c14e8d389a7734ec1518d48a29f209c3ea4e678eda35a63678ce38e8a18fa220c4410a0a338a691c6e709f5338e27d84e307fe2eea650c4e3177531c62ea860e98db0cf41234c5f8c5a182a62bc5d307dd31262678a14988b177c1f84c29843a3b0a613c087080202b2611c00b0489308626f8c170eda1d4260fc53102ea14ea60ec1750a05305e26f869d09ad304614d8e6687b7021c2e283da8473171c1278238981f08746dd4c09842e35a21edc40107b530163cc812c9803101c1bc4aeb8d5248e23fdc3a10752017c1e841fd807607f2179c2f303f91ee600d80c88f6b453c1be47a586aa0aec931408998b6022411842f38fa61ed2118cc7f042e337a044cc5b18fe1fec60280890426304a044c089090611f42438c1f183a0bcc61340898112304414c8c7f06ae0d641188c2705761e92118c089182208c460792a7182e040c2c7803b06c231fc1aa835706b21914120824324fa01fc2e08c2306460fe42128b4e8647079c106820f0ef108c614c8c7f06461ee45758c130576309c10b823095d731fc1678c0095c346bc3bd87f08f7331fc1ab83590f4b2bf41048ae08647120c23e8487183e307461392c51826))) (q (q (ReplayFast.packedGroup 6 0x1c9c0588c07008e34243a3862f0a0e16bc61786d10d6a2f92317c0b1180e011c2d78c411a121ce43a3853d185e1b4435a8be68b5f0adc84744478162301c159c047250108e62848be6821b02c494d9185180d042e0868647051d02c629e854101621eec08585d307e6002c15982388593006c005813285674a6c62e4239a26e30aa085cc350f7631745f48cd71a1202c46858be905920acc08592c925ce08e422384631921111e97390fd193615f401a83b700961acc5db917484733424685857d006a101c0588be90592042c1db83791006217c40487890ffe425c1b082b30956141439c87470a7a07a4042824f0b8e43f42d78239015a42cc93c85f1109a1b3c1a7832116c605a40e8862f0c6216840c687a90e610ace08592c90afa4b9c320866b006a101c1db83790ffe425c67f86430c8e43f46588c9b02260acc11c83210525042e96492e7088e19ac337810b192119be973864321fa042c64d466ba59233643218bf319c9111e66b92e70216324c94f84468217101c01a857d0dfe171c1278085080e00d408544478afa1e0c9648c9106c214f42378897100a2194956866a85932fa4684857d25ce0b242238c97191a0d849648c9108d2225c40288650f42190c33747a1a5ce1e0e87e8c9a8cdf1c04335444797d2342496484470f4234245f492c9088e1edc2be866f0f06190487e8d1708d2191c3e18cb10642044c15982928f6f34242d290fd19111e0e203803506c2171c12781e9109e213442e87830ffe49e429188968cdf43f469044478b8e07a42be844706c221841eb8d1308de190c3d88896888f171c12781e90afa33642e5844719b90b265f48d090afa4b9c33792c921fa0b246468cd90b96337467281e9049e171c223c36708121c04321885c85931ab497384470592326c35a882319150b262038035049e259c16485c7049e101c01a857d21660de440487890a4249e2164c6ad1a42111c16487b692cf093c203803525921ab44308d13088e190c2d7466fa5ce342433786b31926336c68c886186c2120481d90b1112d19be9738d090cde324c66d8d1d049e00d420382c90f6e0eac1d792db19d51ede2e386ad0afa42cc2d786f70c8244a2337cd090d7219bc6908ccd0b3243fa337cd0925ce43f433745af8b8e07a42be836106f21ffc401884d10be16bc2f8466f881215f46728c9b006a0edc1bc824f0b8e2024859878924f2060c3db42bd852e0af433786b519a120ee1118c028f77342410b8c808f6f14f452245f5852e04d22acc10d04f9042e29e85f481631edc0858c3510761564685881312ce10042e2808706ca25bc684857d259202c43dd90b90442085c14b8c4310c2343c5fa8bed19852fd60f2864318f1218620085c50afa16c42f888610f0e309c0758bf498f315f429e92ad10b9310e1118bf08f77204c62e47b782162fcc61a40b18a7a1eec3db878701612fd601f9141026d259e62c896717db068415c813492cf34241108cb890272cc461a45f59012200c3c480b190be02c42fa818325bd1f6617288888ab320ec0858c3512ce4b24684896f03422fcc2ac911d18de204c09a45599a2a34943218d0919c21f645988c6f049632642ac846f100a21945f688138572204a5f6cd2517da214c1a186f7065219c414d8cae97e7068429e92e097db334468487390e8e349436886b5054203c24b3c251186a259c62e8be98586166c8e64bb7852e423a4b3cc35021634244b7857d04a2259c598c04b2129259e9648d090a7a314c63081a10a6a1bdc3918c730ab2259c2378643243928d610e8bee92df00cc62e911d006600d4013909518a520ee61a883b0215259e35686b3227e3192429c2b9069520ee29e92be9027088410b8c768fb3160c2c0857f18a61e8687e8ce48f37175412346ff86f21abe1dd83af076e339c5fe81411a051566357855919ea11bc67e45599a121ce429f874707f615641bc86cf0d630eac26b46afa5da33ca2e6c5a5188515661fd85cd06f2111c2ac45cd87f60edc1bc45c983c21d9c1ae90d122d1156666d8cf71a3a344423792ec8a4f14f4391853088931a2c15d86d68217042c61a438f8b4a30b2085d2c919fe0e3c683810b088b11ac68744418a7e135a085c38f1a0e042c67984e3088a112404f8741039606e429e8441084e164c512926b01fe26a40348bfc88934b2439c87470a7a1b3c2248cff09c611845ee44498a7a3474688846b176d1116683838f021633cc964929f0a7e14f42228d1d1a2e118467644459a121acc688846b26050f661ec86b50d6633221eccd1d0d72334a085cd07071e027c68487410e724b2466b83610b0200d4202810b07b233d467e84690c860df43ff8449109a07940f58c59194a1114393842919f61c044b744498b4a31f21eccd090b020f64202803508d235cc409837c87b34b2467f410ba59233fc0858cf2828314fc2a092d282170e3c68785591a0e214c66b8469080a00d4684858106fa1ffc41084e3089a11240a081012132021c1ec8b610b9a201443288090f121704255809f02161724357822317ea2fcc29383290016091a357c6b50d5a12ac29f84dd084614f43cd8a188b93021c255809f0a7a019c01f85270d6a108c9148a188a4f19ac33786ff052e04c40c180ab054b03440ef8b3101dd042e2ac8d0710a6335c2348405006a34242c0837d0ffe) (ReplayFast.packedGroup 6 0x101c6e34cc38c8a43d2658c05f074932be322810304f9329608187a8994304ac85e45138eb6144a085c36702150e76350839c9807133460141558076055225cc4b924cd26de3aa89b69937142c91b4c998eb2481204ac359012930362c38c0c90f7075443d48338b1e20ca64bc0f92425324e01a92ec8dff160437f43d7853a0f5a36cc3550db1324601a92d8991b133c9174c8b81ae474258cc16d16311446288915698f7163c63d4237849e08da644c6a124ad321e0e991ae990b07548e2489786c2225a086c1230219320e06f910a98fb14f48424c7b80760de263cc1f103de31de1a28c758696310e0b98338987b07b47618e35090e3ad211bc0850b8e08da1cec5770aea1844012839d094d30ee02f83c5226930be3549206985b193c1558688936f13044db4c118d260b52606c3f906e9301e0ba84fe980701b417d8baa97eb1d1439f865b22a92fae3758bea97e7018c1d14bf1837606cc0d24beb82ea113c29584fe97d3175c1f94be78a5611725dbc5a90749018603081cc97632ec45d484c314252ec625f84cd14552eb609b81a496c7078c06d81cc943f12042438ea893572d8c4d58a1f076a40824d5c9ab1b212d8e5b189ab1b1d2d8e50f9010968b0ebc7814a63a0920ebc8334a4b94960a641518fcc9497304474c4a45948a0a6c14c8e8e948b39941518fc4946328c47e982a31cd528c614d82991d59287e1dd83b1208926ae6ce83af1b3125be63f82170426333a4b3c6530525232e2a080df039923260ec816090f714342a348619192232c2bc485d896e260a427c84f10ba2c2409289fc90bb04ac09389d6909f26bc525812914a9212e22185111d3921263118578907b1d9c70a483b8bd21d5c31b483380764baa415c08f048d1f0e39b873f0e4d1eee3b486ce8a27144c36e920f244e22340d391da8f5f078c05f90fa8b83119c23f847d0b8233922cdc59b228913561e384d48f53191413d477f85460a7462546ff875e45ea358c1230dfd1abe9658cfe8b9b142c50f45cb820a040c65545c1a59633622dac83b18dd16ce2cc82c50401155e415887a8aab1b2c2a645538ebe48f22a6c2bb063d135629f853d227a11642b0800d21250f5e081864522f220921e6c1e5107a441c424438f8b32212a15fc22318b9081e89b863e840b14fc358415b858a49820acc19d23fd055e02082028283041423392bc81a71f4c0f5884d04fa17048ec4051857e4982027c59f0b4a013c5f892f10b4a168c63d404f809e0a5c2a6859f00ce034c2558141077a088c2d985cd1026081401581590b960dec404877f00a2440c1e68a0a80a3204c01587390e8e0024028820700de166407586cf1355034e02782970b4a034c64481570162204c2938c0d0b9a011414d86af18e9055e2d185a501a6322402782970b3e0a8c2e681570012423a0abd10318f5034e2d28c850e6216941128c76809f168c2d2859f009e321406985cb18f614fc2a083c10741054615f820481a716940ab80d3090e11c40a88c8881a7034c2d2804f190a056c64486cb227e32120adc157007205562a6855302a9055e2d2804f190a034c2a685531026149c2e692c90e6200ec6418c8908de05562da85b322e9013e0aa85a5009e322435984ab0e8e1ce43678141145105563a384ab0e72013c367814125f9013e2d2804f02a34b2c641404f82aa05442cb815702b6013c2e6415b8b4a310a0abc5a30b4a4bbc63d41558576034a0a8c5cb076e05043d4854d0aa6041401c8b4506f61ffc41084b7089505062d2814119124b2c0a88c8308c6172a0a0c5a508ca11fc0a08c8282a316949658c8308ce118405883d725223032069c5a518ee034c40987ba82834b2429340d381a616946428c7702b61d1c39c86d70d7214fc51884ad1451034e2d28c77109e055c96285a50b4631dc2a685530e7214fc3a3814119d21f0c1c7885d10c2034c64486d10d6a13741d583c722ea172a069c1570f860e3c2d28c7709aa172c96285a3028233a4430885d020a2fac25585a10a9a154c2aa855708820eac1bd8b450ffe20240aa815110421e64226844b025e12440b588330f5e034c4b382b50f75259e2a08b2689ab0f1c39c874724da1b4426a48618b4a11c423985cb24da322242ec85d006e173242ec813007244742e541578b4a168c63b87c3071e055c63d484f844a2fc20abc5a50a9a167c29f853d0a820e84881814118ea2fc41d583c1002a040c0ab85cb168a11c422c8c828f87169463b8123021a1eee11085cc8f6f1ce429f87470da213623d4c8131a12167c2d285a30b9a31ec881805f25fd1e8604782448f07164493d47318d9644fa357c113218518c623483f71941149e4098d091856085c61644118b26012494142bd8a7a150420890ec833f011c2d7410d8dfe043429e819f057a107c29942bd821a1bfc0cf853d0a66342408686ff0a4e4b2402383f50e621abc87e86311a2a3494237864306ea201443282bd211d18c668486ff021a208c39886af0e961ce431f819f0e8e1b4489f87390e8e1b4437f810d0836011c28280b11a1214fc2a083d90c620f248b287fa8c6314f45d88a63175a18c496847318836335a293c57d0b0215fc6708d250836149a37fc0b1183119be0ef908c8cd707a42be9232821b2cc4086462f8606111e8f78160821b30ec0868c3d088e310438087410e72)) (q (ReplayFast.packedGroup 6 0x1cdc93c4a4d8e7e1cdc526530d8a1a2eea87fc2511dd929ae5de851b14d5422e3b181db211537166e284cf21fd4c2e3a6874b2613047422c52f5801e00740644447824e111a74ece9d08de3a0a4c3d2f522922396472850d130d489e39f8745244d4ab63b28636a1ff13044fe4b438ec6422a3f1c75f16864ab487f87e30a8d4c1e0f090d18ece152c86892148c6b1d9431a53058e6e1d14981c67d0da14c065eb84b714514bf633e86d2a5eb1d9431a887123214bb60c081cca5d7092c78f52378366070c07f50198e7e05dc6d68338a02f36b414a49a38956268a580c3fb1fd50c9660e8530835306a419248999602405c44c8409080a4062889c4d10595148e2919112a1ab1d5426790d4a45348dc8e149a3a39628324cecff70d663fea35acff520be1ad482d49919b5a009217fc11f08b90be64c882f906220bfc4cd49919346264417b899c949348a452452e189f606022acc6450ab1465e39f8745232d4b7e1d78a449a3f1d343a5874505d2073468f8dad8e9a1d2c08b8daca5bb40346fd84071fbd2f363b2835c94db137c7fa423994da2f3453682389477385451d52db8b520ea296cc0df08711d3e3b0874ea5a705a44f7406581b60192968cd9b20860ed482d4a7d8a3e142453e52cf83c207540ed89aea59b143428d8ba4a57f366c80e83bb20b54af66178a0c8527006c14952ad83b6280a94fc5a90741472e8ec91caa537175c1f751298c9e44a2045c74d0e96023404581cca16b1d343a5922f235e42d2941c5d9048949ee04b81cca4f30b143935267855a0ce2930c44f0951496625a8a22a4af002400980c8a4a705348e882e8a4a3186c91ec33d04850dce5298a5506e62942022c0450192006c099523b83de07c44aa8dc3126148de3469254a467004c1d2515d8986146c8ae472f8cca1d7c397522f8bb2090a828c3d520a148b602e814ea45304940948a4ea2bf011c03e5151a2a206a48af52278cf2196a8afc12722bd48763fd83c8a437130c25f89c0a4270a1417148f591ea23cc2bc52058eb24812480c90111fe4552441c5190b91111e0ec8761027a111a0b0c12703b2148c44187f50ff21e7c3d38160a41f0c0c07852078a5e180c3e151ff8e7e1d148aa81ef03e24732145c73f0e8a0a2c8e6d1ff05d142168e69085139d3a863aa81d51d41042e0f5810aa40b076c26181290a324bd28ffc1bb067147ce2e78608a3df07c417151db8bb21e827e2c1cf0a8e210c420879f0f4605867e281609d431484332872f8e5e151a743c5cf0c152126313884882bf146c093854522fe057a569cea108c63a1a55cc011003e0322268c74d0e96131e0888132898b131455c89cf098e2b4a262c4c509a2132455944c5938213144e351d986de0dac25051d183e20dbc32c8578a39b130484289c6916322bc4588578a3030a7476f51518986076c093918122a1472e30884a69b6b3a949298db4a38b1d6428e85429c0f082472b472f9086210443e88750d7a1cbc703515b897e075428d915aa20f129c88384a0a35f024c12251a9a272140a592cbcd0cce2c9258cd05b203a0ebc821479196321e4464551978a0606ec25450fd815243f2601c13d18050e3606b8143071945ee09f8b0ea2f319a407844318fce1eb21c6c38d0d2e10c264cc75916650c2e7fb8fe5075e3f5a182c30b06220c144dd430b937e0c2c54349b783b626dc331872f193145d629691a8a2d30ca41215165876a387a8add15b0a8945768c085449dc30534174470ba3e61c2a71fc51f014a38726c7c143091d2bf68ae8548949329240938afc946328c471f8ee11e59292e5258f191c820a7476d4d3b9a76363a8abc76316653b8614e82a31dc1451609e8cec903f1d6428c85468863207c2185133968a3c52885d0bf02c518ce0ed8632a20f051c22e4a6394c640925a2cb451de9440e09e8b32a1ff04f460850fd83aa465a87dc50109f605e489c44918d22124287cc7630a95430e3b185429c7f28c47244a45948a38fa85ec7dd05ad42e644191b9241d42ce25b8bd4a12b00ec1be508d8222053a319c7630c66152a842c4c3099e2b4a6f9c75b161d36b608d81cc99db1d8c67643f99b5a37f46f783f91be541260bf817708b9411e0a682e6a077367c83283b5208d3f4e2678ad89af7046c68f488f82d6223c9074d3b83e634ec6a282991af53f3619482ca9f8b06a40c64f0f8ec22c3a784c76324793c1e1898a029db312240a74b0f83b22c3a71fcf091c7e0a7476c4193811a064a779d0c505d1373677f8dcd07f63c3a74cc1db19353a3e15b90d89cd71b7492c4e658bd217ac5cf4e358a521c9a70ac5210b9134966928a3909862f826e2ca0509862e1a6e1c17f0671363e69d8d5a8fb71d840ec87da8e9f0d743a786be9ae733ac5c24d25899e13045134d2180c612641d34d1f86560a4a646cc8d2459154e26785529a333a1450f8eac9a2b135c22e84a89a270914688c00b002601e267ec6cb0b3933ee02e82e899ef12d44e44cf59e563c1c1d78efe95b3273c25b8ad88327064c0604cd1808a3342676c4cd166533ae0f08cd899d302340c980c88fb748ec3ed835c99bb0cbc1234cd98ece33568e5918699a30674098801b018102ce08e845e815f02cc00080ae90d71ec48544415882a4372319c84510d618ca667cccf1de610046e14ccf880e0fe46e24ccd9dea) (ReplayFast.packedGroup 6 0x1146924d618cda4c826adc25f04cd35666ac8eee9a4b4c146924d599bfa092c7c6421584a208526aac1d5024e45726a6c24f083534b66a68d2c842b08547d44b2f965e3b341278dc89a9b093c1288d468117093c128808b1d9135167d28e2904963c8a69fcd3f1eea3cac10a8da89a7f04b46ac82171acd04b6111812c9a73124c0904871843a400a31ac8710c69349691b933695732ae48c84c2da60a137a5b4d2cf16d130a63a2931f09b512e60ec84b896d3184c5a18b68981f20f46e24c0d8c2634946e28c09a42a2ae643892ac930f1eec18e4633930e22ec3198958943f35946aa82171b4d21e63a6874b234d1ef618e814d09b1105620a821504463dc23dccdcb042a376a3bcc31d263919b615b91de8b1301643bc45539a56085c69a441b981e372a20acf27043a3af2146ce57042a39220fec2a705d105c60fe858f007605c206dc58b1e59022e76984871c6d0116997804501b603cc07d808b223a0a349488588851b44743a6874b00921cfc39b8727083633a40e6931d06821cdc39f872708361ee492b932f0e8a0a346c287ba851b1cfc39b83410e4e106c92b932f0c3e1d1418e931f25b64b841e7412d981a3b02045c61f07960dac04586810cfa4cb4867801725b630b498e408b8e7e1d143a6874b07960dac1e884ab0c3e0eac04f86f7052e1cdc1a08727067a14146bc92db0926126426981cd01164c7c1738889263a07b4867804705860ab42bd8ce9004a0fd42948101082a04b46c68d3d1a7e0a346a2412d90f200bc40487990b92368c6cb812d025e2e1c2a98b82882b3f7c7a2821d1af90d967368e7b08de39c206dc63b008902f60fe87bd18f501161b290cf008a0aec98e4045808a10541b2873f0e6e429c3934045808a0f449974045882a0d948678045017a106c2c440bd95721c8c9978045017e2ae419e83cb017a134c33680db01f635e205ec04506ca433c05f80b7017a2ae4133932f07960dac19e80dd01f635e44c88a1f22252ae620a8365219e162639f87370e8a1c9c52682b10cfa0b8c4449324808b0d9494280448b07161c2c08f2a883f160c2c4858f207d01161b280450cf20d0455c92f51c02099a022c341008a4cbc20f834109a6495c336c66d0795107e1b290cf082a0d0439b873f0e4e2ae497a9257265e0f2c50f8863083e099c7008285111236246af82171a95107e1a09257083d287e3a2931f0cdb4cc496d441f87961d14133862b25b64c7c994441586ca4cbc743841d07a20d9407d8e87219e4cc420e932f01e6107c20b80bd016e02fc2e78721079616a41b583f507561bdc14b841509264b6c00b85790c8213449638c290cda35546a68d391ab6121401c90f48cdb287c2c1866c943f36ac6ca8a1f007643d2336cd610cda30226b0c877100e31ec10b8d60985336046c98c290b0215fc7804d939e5a3bf450f802f21e930a66c9866d1851364e43b8807043a21e475a4d81805a08541118f771eb6287c87a4415867a0f2c1b5873f09f610546c0899125b6489c26890169b031d343a5801500c64bb220ac5a906d64c1426982a725b6489c00b857886cb1a042af932f0e9a1cfc3a5873721ba0d0439380f301f6099c315841506ca0dfc024925719d207346c083cf0a664b6c24e85029b030124997837f0b360d043a6874b19d207343dc9257265e13446c093051b0b134c18a814e9b031a0419e85611a86405c9704c0d843a3caa1b2c55f0e6e1cfc34090dd0e4e099c315841501f603cc19e882b068215ec99783ab0e8a364c15b82c3055a0f441e586d105c635e496d888909264ca46c48d3f1b0235ac6c68d8b1abe36146be85a506ca171460681e90c861ec26d1ce77043a39426cbcd97090e11c48004d979fc611cc7ec4d93a1ba4c426bcc74d0e96004c00a806324ae073429481809a8b19c432186451af1350e18e930e9a7f364c69f8d4308de35126c9cd93090e11c46d14d939b2e11cc6c94f1d88e23c7280bc745263e0b2c8239016a6771914338533785ce2222970d33709b11ee600687b8a1bb03ec079932f04ce18ac1a086050b260f441e5855f21ba1d3439f874b24ae4b6c24c8493039a022c064800d067a1c949704d5d9ae2085c6ae4e499cae0874796902b1c914ce677b8e3d08e63c025b4cceb16d14cde18a9304a66b0ba418e4d879b0e3ba410a8f4aa65f1cdc3a291df219e0adc2cc86d109be0ab464682e3265d4cce33e84dea66318ac133532f91123fd2996c6810cf24552995c83d15554c7698e9324a6534ca411282191ec94ca67fb821d1e914c9e5b2830d14114c76993931d1aa14c9e10c821f1d714c967a48ee7042a360a991c2a7056e489c2ce8e00a6433fdc7a4821d1b054c7e18e82a71dc130b63a28c2d1dc20c7298ec2131ac50eee7eb8d8307763fda98dc67d0f75477e97e91dea6332d245cb8e0715ed4c5e98b821d04463aba98bced1042a3cfa97ed2fd262b08741118eb8a5fb3c5410a8f6492eb42044ba4d2d9a5a09346944fa9849a37426a4c24b1f5134de69b8d491ab148f62ec923c965f0934597497b8e6e1d1497e497592f612d44ba499183e22642056c03501594c4e01c848721e90bfe32c82fe90c71c8c16540ad8b8e093c042886301593d7e6b5824d1a9501567c1824d1dc9014e02a80531ebd498626b92610a654c46340859ca61f405c16552798e7e)))) (q (q (q (ReplayFast.packedGroup 6 0x12a409d81fd1cb2201c90a87f50f3e058c5138635145107f67a69009042e3baa07bc30d1439009e3a281fd01ee4c6c1a08026889f003400a8078804f01144678b431a22336452680270c3a187c658874509ae113c2948be9084a0da402180790c22005468a444f808a233c68880270c3e4a6c5a18cd9056e293430e8cb10e8a14cc8cb845106de12542278d152622455207bc045119e344466c833d068229343a6874b007a03dc48080790a523aa20fecd45004e188466c923d149a141415b88cf0c3e0bac3a28c2903fa4c7c09d8a0d0f292406022803d1a224aba467c0271202336452685050c4248f415b861f05d61d146a2931b03fa4c7c09d879510bb42047109300896b12d442e88ce896b133c25a88609c43133c92c4795867a2cbc6b385c925162a6c5408aa30ebe0d3c3ca4d678b922ab26b2c5c91541240615d8045004e336407e80f501f20adc1e39311095629342828621247a01c417580670e7e1d141a082a71ace134c18a92cf1c8e196c30e861b19f224044588545027e45fc5d5408b9cae390c0458a6b100236043ba85a50b0216fa045ce571c8629ac7148c7b01163cba66cc63b004d303e4e384cd1565009e99882bb008a303c3198cd9181e01140218027149a1d1403c801500ba07f43dd8d1580860e0c1c385290ac2345266cc267004e011460786331ab603e43148625149a141415b87451c9a336267ccd3519f238841258f1699b34c4498d8cd9165e2c646b24ea9802a060402d4e4d808a303c68880fd004e3aa472680789d530cf41a08a4d0e9a1d2c00c8017002a016c99184eb0301393660784d7004e0adc988804501f218a4312833d068229343a2800f00224c8c2bc849524c239342124e97938e12dc5664e7b895a130c4e44e718af222c425b88fe9ca741e479182171edd303e3a28e532636009c5268505056e0bac60789869c5f41947b382171e2d175e2eb83ea9a933cac6a48e2e9ca7009c02282b7078e4c442558a4d05d6359c33e84d3062a0a9c72982671ab61cfc07c80dd0c521894038850500ce1d1407e8e470cb634d4458932b152a455a729c0271ace19f402286ad078e0ae414b86f7075641a48118da71d2d391e3a6874b023a4c2c27592189c1b14a4212836d17d236de00e8e009af3085c70f4cd9863a2834649d25321453246648901107664082648c3b7075a41125b4d01d080a386a5a1c00f002e01e2013d331004d18ce02f8bb6804f1d14013863326360c7402282b7054e33ec5db8c2f141a261a31ac5b90c69261e7888f63042e416a319c045254618ca472cb850986280a43ccf691d3611f42318ea28c671c9401387450e4218cc4c3480794aa14345c14633804e01141a092cf054e01cc03885cf0bc61cfc3098745062a0ba498f81bb038603e41338d5b0c564b6c1e483690b26182c2078501013a421c4ba8633100e2d0c47248079ed6085c78f402790f24ccc02292a3004d10ce01f84d0804f011443c802706e7164c1c34027804e099a0a5c5a9086632c2013c33d008a21e468883410e4a3514314862b1962009c2118be909ae052c24a8e4c82971cfc3a284a9037613fa013c5cf0c1615ec7238879008a18a43158cb105720d04392833d1a8a178c17586f7052e009c6f1862b0c5232c425584df09ae2da4356849514c639343398877100e052c6498c9107ee38420a5cceb16dd009e17585e30956173c30592cf0af60a5c39f87451af2135c35684a90376052c6f184ff00f20fac0138b6914c619cc43b880706fa0dcc28f8c9399b2324c8264cd99b6e38ac37f8e0c86e733641b94e4790f20114314862b19620ae41a0872509560bac7234e4d81ba1d343a580fd023a073404c84f50301391e2f18de316d2298c24084871d25360683984711d5921e63a288790cfa360243cc045254603f407a807300e20f1c6a2806704ce1c9443c4a6b88de121c53582171d3d390e72b93391c92085c6fed02b20812f365358f1d1c9929ae23784871c8521e631583ab09560bac14b8341054e0ae46b386ad09a60c547238a6b0c0a108c1b68879244e39647008ceb129921e63a6873f0e964c2c43c811d232a15dc0124a6b8e7e1bdc743857b0ac221e45e68e591bc637f440288650ce638a42028b4f16de29ac50a813d1ca5396672b8f1b042e346481584832081391e37b8da91c8e36aa6b3c2a70e8a359a729c765161d391e6d38e591d52085c7234e51831204bc00280aa9c9338f472982171d0938a66ee8dcf042e38c26fec37b007200ec7204de39dea3d4c10b90209b5741ec79482171ee536a67ac8efb042e40e26d3c58b0072121c8b98672879b092c1e64d4581f2011220bc091082e0322597cb2f1a8935866b08d5883fb07f418e4a53a292294a6d1c8892641365610a8d3e9b2736145528b5915e208b467c4d858a8a1d7c42091510f4626fc4fc90fd13dd33e669a8f9c83fb1d140fe4bcda1f6315c00d913922d9287e3b18cf92185105620a8a1e8c6b18d45e64b8b896e2e2a5b8c9f9096e2dc2517cd85144e12b45174d85898642ca53ec763231e18da535ca7d14d536061558d668f2b05a406b87949af30c7457584d89acf0c7477084d89acb434c54f4d619d8e093c6e04d359a6a35361268de29a6b371c1278eca842b34b410a8d4d262d34ae55082f51521349669a821b1a5501166b0866d0e8a) (ReplayFast.packedGroup 6 0x18ac608843a98c71b9c371873d09a61eec33d91070736032a18dc7690e4d081e3b5861f23d2037c6318c83040e017c18d861f21361dac31f85f91fe244d46a1c1e30e4a0692631c0f9040f0c6c06f861f2136320c2a0876b03c603fc3d780bb1a86081c2a0861f18c6027c30f876b0c7e10446b24d438e9216ac6ad8ff121b607346a18c7c9ab71dac2e9863e8637187c3b5831b0c7d318e3b588950ea21b9c86d431b99060e5c1ca91e106d6187c06f909b0a821dac0f186030bf217fc18d84ab1ab615e40658c630ea20d5c6c0831d111232f26c0c6750f75346e1ab831d11123612631cff10e92194435181cd18fa053c00d83f08637320c1b583970bfe356c06585f90af21dac30f81e30c06037c84d8ff1072a47842a0831b18fa0fc486d800b003603fc89b83c518c607343a886a3029d318e63f8c63042e346a18dcc8306d60e5c2ff8d5b019617e42bc876b0c3e1504328831b0ea1356e30f8c830c06037c84d85f9072a00741f88c7d0aee008489c431b9906356c2ff831b251a360218dc3570e92037c0f180ff25460f141a087210f760c6c1788d8592de31326c0c09f219e35960ce80889ab7187c6a2c76b0c7d350e24e8063074d346634e84a69a2b174c1f94cf787424a7c66cc5ab0ea13226213842318f7164c8494c2d98fa1b9c89d872698532d448158d18982338241304c0da38e0ba21d7c3af1d29115e326845696a336048204b4d8aba159c3044b39848e098203bc05f00ed2b660e880a3111d0b562ed83ea83531fd43f887dd0fca06a416a4a598e7e294e399863e949b053477990a284b7096c90a46398ec618e250ec10502063f021d7ce7d075e3a2a4bdc51b0a0e29620b8c48702e1160e2c78582856b0ad489448f98dce45d2219c6a9208d0a3e0a38c8880ab0dac84e404583d60a3a013c027086625ec02a80450e8a34445a188f9008601e402f8e2d1112268c7fa48f9808a01546a288f9143a344421584250a52290e4808be8943b011402a8d111a8a009c219897b11f2240494d901301ee25b66468ff4920318ac30f826685fb240417e8b7692030bd41878b5085fb0bf459d48cf919e0bf41878b3891f310cc0138055008a4c14951874511f222248238a0d015923e69519305191a18d2467cb4d05ea2daa449c721059510ce02a8027185902b6056822104363aea056cf2104263db202ac045015a0f0c02a8027260a44742198889185e261c6e290810fc70c341878a2888673514056911d004e4c1402a84331126188492887e29127356c3f1c63519f24212263cad91fa633da056c027260a02b44448745098e19e615682e2898f009c98280ad1112224c02a84330e8a411c3a291ef07924c442d487fb24262122056c055086601140138073075603ac6a284c7088e1bdc14b82c3040615ec2af86811fea0cf433c80ad04be090a33ccfe11cf248d46d3900e898f10cc0138d45088e1bdc07584d1098e097c91e44c7898e15f405644d19dde3d4410b900c80ab10cc0228027260a1d141e380551112224c8f782e3050a0ab498888cf22aa099a07bc4d101ee2dda268c30f062627e2263cfdf0b0e131a045cff71e92085c7734055886601141e380f9004e01cc0758055040615ec19e808b084a382422386f71ff202b66fa8f87015a3f5a263cdfb1f1602b47ef408b8866011402a833d0682009c07c9279078e111c982808a888f3fe41fccdf5080e3f5a045c50509564b3c52985c916ee36145b74055808a03e41e3843301160154391842a80ab022c33c8433008a0f1c98880f90956009c98283ab00ce131c1a0844707f21884928862d09a20152223c61f06da4a6c00e932c80ab1bdc2238d5900aa161c3f1880310be17bc2e38ddf10c7094476347e386f231ec01a8dc089a31d143f182e2898f099c6ad84c707f233e447c88f71c01131e315836d1b6e4a6a045c433008a0f1c98880f901fa03d41e284ab004e4c1403983ab00ce1cfc39b874506821c9c28284d110c609c4263862d0c361874310925123a224041fa92cf09b2411c254813b229225b45c3808b1acd25b64b688430ebe151a4b6c79f0fba058c60889e29203131c01387370e7e10cc3938045068218849288505067a03e42559305259e33e46b385c91b264a2a3f1c61d0c3607c43a287e3050a0fe41b69154898f009c39b873f08661c9c022807301ea03f41a084d110c609c428283c7262201c407c83c509564c1403382671ab618ac4808e0d050a131c50e8ff69203189431493110e6e1cfc393886323a236b413881f10a0a0cf4480836d1c020a144b692dd143a131e8a484c6943b33e42dc8d6692db33e46b249018e8a0fe43f18d430aea009404e81bb095233e456289c315422a547874447958a290c4e18aa11522111c55e47e3a3de0b8c1738285027615e4461896d1e1e251a3cad0311c4a0fec82944c7971e1f8c50144338c76009c98287210866011495185e3004e131c30282670f2a233e3a28889112647bc17182851c011e5660686359dd23d2c10b9002898f009c0228341067a10cc951807300e21d343a587451d0e15842c980f501fa099c1e4862b25b6411c2638d428867009c02280fd01ea4a8c2f1807300e21c9421944519eca084c78a443386824b3c19e83c5078e12ac03386130e8a136421990470596405c44481f11b5a15d432c802522da)) (q (ReplayFast.packedGroup 6 0x3441ea81d70bc6035420580a711e1035640b88191036211406a842e83af10fc4a580a3128e0f54452801f0ae20da4008836d11e203148b580a7199e385c0fa824d0bda24746f08c6d12c1030e21f894b014622944a3801f00220db4923895722f2237c0618e3e814701ac1b6836903ae229421081df06d20dbc2f1860311e225843ac8c85108221d405188df22f2255c28586dd0e06407c82b846f129d028e29080a2990b3214924917e95b345e44ab41d7887e252c452806b03be034428281d70c0625843ac8549108a1e3425188a48147077c3ac854910821e8c1b6836f01462b64894816712ae1b6c281466f8a56255c4a786631b09075e21f894b114a077c06881d70a5e14ac4b08957249221143c684a3a0ee03ba0ebc01f06d200441b680c108490296251895280d710fc4a5895b0c2a2294068836906d6450c05289610eae075c03584fb87962502052c8a520ee256c21f894b01a202920ebc1d711790296052895703be03bc3c688452312141c4a740a586da0dbc47c86e711be13ec2828529128e0294337443f8c5610fa8c8c9330dba463e5718956a2ff255c8bc88de887f0dac1b680e9087d41de4528069117941ae835903108de41da8bcc175240145d630f84369647475c59191ce92fb133c25b917512fa1a744bb5175895612dc8ec8976a2e71a7c1714dcd89a63a2a667cccf1b994586189830f140d2f9e5f381a4830300340058195030113ce3a884f3208d457638c87110ea1455e26584cf13b14546209909aa29b19fc36a513b85020c7a7b6c5ab0d524a5a28fc1690a3e02a47b65135a03a417c2438e9094eb142428f851714e944a629081d52365444e2d5869d252d371630f863299bf371466f510d8b221b3a885c36b07364ae485345cf8b9e17443a84c938d52324a734cea71c8a0a6c7344be394ee2e1470a8be2a1fb1da436b4f299e52391277fc4e90a693bf633f859c97172e2c5014a8d8d2e04fc8858a8c823f3b8408f90a28c9b193422e45838e8a1cdc36b441f883e160c77f857d1df943e633a867b0af142fe26789cc891b04fc25b8163217e1232870cfd908ca3f8a86ece8908ee3a0a86dc5ab0d3a0ea27e1cfc31c3d430e7a186b31e7542ce34f82e8a14f1a74252509da29e09f2846c0df01b20fba229c36b0736051c22950818c8a09f2229c4a508a615e2825d04b07f6386a83dc4bd027e442c24850738eda3a2c87183a8a0db187c96d4f2781be3c9a408c1d50a1a15221dfd0f9108620441df4ee18d523b8266fccdf1e010e561ca8f1ca023403c8088dfea0a7026c2ef8244a08f194422e50418abe15bc34542118fa6079c3228103109a1dc410887a8a07f14fc8e950398ca60a52816c49f0751408e1958294822b00fc08a4f299e52121423c8f249e533ca423f8f1e85a31d6c0b5851505a1139e28483d509cd31ce35182e705d20a1418f44e78a92477427347b984461ee23bfcc2b0efe31ca80bc5b319c61b42808c24f1f1d3f4e120809324f51f063e087de9b2f36bc2388dee86cb365c1b24da79fa6388a592c307062603c232acda70caa2c92804c3c723e1230e4a389450049230646188c10049400e8a68f0a9fa7409420390689f87408420390649f83174c1f84fa9a11a0732678c3fb19e13e962b985650c1d2c066fa8b011fad3e768fd80aa9e0f108c68a842a99bf07cc6e28fc305323a2206dc58101b52e3e1878f06947328e41868b8e8803417482584011c35144e1ea8512947b0c3451e46078ae2158c3034c5184c2099a5fcc1ef04c112e65df8b6f09722852141c28305c108c65fc823118a12fe63a6873b06b2337c5fc92a3251d337e63f821d19bd3dd615c80889ee704448f34ea595a63a9481a847120d92b4e569847d08ce40b21c6c61907193dc65338521178107a60f480850ee116260f385889d0f004c743470b8eb21c2a226c6430899143e28791588e571a74250448f8e561ca4221848f09ca20b641b882c9edf0d6431487509edb07548704f63858e04d20bcc17d02f13d6e40590129de73bcc1e443818b2e0e027acc627073e10f2764c36d0b223b227a6c18f0c9a19240e284a49de73bcc405417982f200927a5c3410a653d2637385029e5b02fc2114ae382fe2b8a377c6eb0dde15e2793c61f21353c7606f843c9df7003c01081329de7010c1e74ec98ba615e275ec63b0ea1209e41388769d5b010494c4ea98eda18fa745c76d0d3a1b3a731c05f1cc53a1e00580749cfb104c30642798c8a0a6c13c4e63878601e272cc04100f1045608a80249c9b17141ee46398c2a146c31c4e478c3e443490b4e4386ae1a7c3a84c458136311271ec69d0da138a6007801d018937166e282a30536398a710c6a5094d383619892109b8b38f414e8ed69b6f163493446558cc645e2328c6550ca21d426d6c6a10ea219542544da797822c743328bbe8d1b1a3419347078d1a1c1a0c7c64b0c921d42051c1d10146063a6c9c6e90671361636e850f0e05332606b9160998f332466381cc91171864104888a9acb0c4435e4cd58eca078466a4c278d361a642bc482f861a20ba43ec76d22de1a6433a86d083bb077443e46bf8d2212f435f45f7984e17dc1ed4bab83ba01a443ed19f01dd20be03486bd9756464c8c34473827e1a443b0835d0fea1e7c417887d1192490c23986bc892304fc25e84909ab7) (ReplayFast.packedGroup 6 0x4fc464418b861e38520b4c087000d057e30c8af88187438423d8463200101ae0b4815f0956030c0c581ad00d6133c4b141ad86d20dac1e488be8317133425580c3099623420afc9770aea158c2b8856b02bd05a6256897d118d057e261886081db3bc47c7824b1bfd03563ad907e819f07043a840a58076163c1fb87b516c1028e163834a80471e54011901507fe3812035c36906d60f22011c3f7080a384a00fc50b25ed0066753847120dd004606780d512c201ac48883530046006400f836900220db4076894b014a035c461816903a2028c46f81d50b4e057c2128953013e0ec44a7818b1179028e051801f06d214bc05f8f0682bf07440af883f0359074606a896100320044011801f019e03b405288c30146255c1b485050a1a3c1c05f88de835b22f425b813f00320044011801f019e03b405288c302d203544b080a312ae151c247894e82bf00640088023003e033c07680a5118605a403589111296035c1a9815f0ef505a606a89610146255c0b5816d11be0cfc49940a38a52028a076c36b06da4b62052c0d512c201ac488835306de252c06b80ed12ae31f405181ad11be14140b381d5014a151441f877b0762254c0afc13f1179029606a8961035a06ec4a7836b06de12ac25680a481db252c06a896100d6244428483d519161e4440e881b126620dc41f80ed067e237a076d0df0e522042067c06b04da03544b080230032007c1b4801106da057c4618603084a229406a896100320044011801f02be230c0b4852f11be0744282894f00d62444067809f03ae252c076878b0f1a1f34422888b0a8a42ec49284210d3e25720b4c0d512c200640088023003e057c46186030815057e0af8168835b0db41b78f48835712ac43c415f914a077c035891106da0dbc47880a723922c8c3c5822d103624cc645918e81ab057c06a88df0a0a142c56c416983ae252a0afc75902be22940ef8549108a1e340358911019e128a0afc1ab02be178c1b4836d084a05a20d5c15f01aa237c05f81698a3e251a0afc94f01aa237c0d5917912ae142c0b4875902be01ac4888353035a215442888470fde221c2a485430e06069c23284e4835b035446f81ab22f2255c285875902be1a3c210912d0a8506ae0d681690356256c3ac80d511be057c035891106a60dac1b785050a56255c4a784370cde1c0c4ae865d0cd2247421f8843107e1e7c41a885109f6254c5758dcd124a10bc45e44fb8d2e143c4928933062a0a048b9443f8a0a057c3ac84370e06253c1b4836f0a8611ec232901a886f253c28281690eb2057c035891106a62234443884710a2150c3478421895612b48ec8952835b251c0d5895b01aa237c0d6917912ae0db40eb9247129506b637b81ad09c214c20d6c95700d6244406a88df06da0dbc60e873f06d610dc4a5861915c624cc03589470a3a1d6448881ad11e106ae37b806b12220dac1b6836f0c5a10fc282842125b2252c27d89470c0e41444ab88f115c606ac49944fb887e141403589110c2e1d6406a88df02be14ac4ab894f0c6e29f450f886f10d2069c3f7887523a910fe31680d511be1bdc8bc89570a1610841b4836d20c23cb4303442180d6244430b88a503be29f2205c36906da10821d8c36b06de2bac492813d1179057e1b6836f0dbe464206ac16901aa25743aa840b00d624441a9836d06de0754290815f0a8e20fc423885524ba46420b4c06b12220dac1b686130c3210dc4a5415f899e22f206ac52103aa1d641b6836f129e057c571893302d20ec44a984ad0a8e21043d180d487630dbc1b68ae3126605a434e91d9117a134c093915b1281057e4a7852103aa060c37b802306d200441b5836f12ae14d421f895315d61a7449291d9117a04cc09e84ab09a6049c7468e8312820ec40af443f8a4207543ac84ad0a2247742a341d786d60db48ba406b89f6075c1a484fb03ae2584035895b0eae10fc4a588df004600642b1801f0ae20da4008836d06de2b8c4ab851513c2230c47886090bd2109404f888f039e22f2035c26300d513ee035863909f6255c05185290b7513ee27d81d711be14340ea843f129601ac2d385bb0c73098c4ad45bb89f6158c2b88c5e8b4f178c301895b0c2a29f227dc94f03ae237c21f894b00d60da41b582630b4e256c31c85bb09f510a626b8c170951075e035826300d623c4214896112b610fc4a585630ae218241b6836f03ae2b8c4ab87b9128e17a41b6905083af23c44b0895b0eae18544998817128e20ec888886912ae21d48bc850503ad205e2b885630c121ee61b4836d017e1092214c06b06da23e44ab88f1087e252c131895b0f7210a44a385eb20a11ee62b1857106d20db430580bf0a5e108a2d3c36906da03e42129013128d10a61b4836d017e14bc2144523896e2cca20dc7b90835062e4cc818a83af17a492a40a386da0dbc691406b8146188403540d58a4622f2061c69d23b1028e0618505114a028c4a381df03ae25843ac8549108221d41b7836d01aa255c571893324aa147e2f688f0885f300c4a0440b86d60dbc3498691124a2bac4a941d786de0db406a895715c624cc1a7853d0186141445281df087e252c051894700d603441ac876b18fa1b9c46f8751129e05a40eb895d0ebe130428f88f083af390c34e892512a612b40a185a681ab030c28288a503be10fc4a580a3128e))) (q (q (ReplayFast.packedGroup 6 0x96c28285bb2365096e4af81ef03da34d4066825b06760ae449881a5045a05d47cc850b12a9096e4af83450a1225542dd8c9a84a70bac0f681ef1a6a1d9c86981e1242a33ac28287f50fe21fcc255879f0fca21d4129834518f249dc0b986db0e8206940e6831f024604ec2b8815d0cba1c1446942538a0a03340f7833b05760ae40d2816702ea145c116919b1f3e0c9c37d89888287050c129921511dd094e06681f11dc223ac10485770aca15cc2b687f50fe21e7c3e68cc911f6187c1ca85488287094c06688ff11d608240a1869711de485417a90bd0fe9094e47781fb242a1fe4423825b03c2242440f88fc83f703340fd862f040e094c11688ef11f6078490a87670c32035c3fc825d108e0824475854b04b700440f88ee10aee15942b9856d1ce1094e317820703e20cfc0668931126e078430c80d704ba08244908ee11272434425b88b883f7033412c8265019a081c0fd88ef04b623ea0fdc207068207ec06681ed03de07d47578209040e078c3b580cd03da07bc13a8949239e1f3c3e3825504a6178c04f8cf884eb07c419f80cd0aee008490a919d0fe21fcc3e687c7239e0954129893712ca249c2f1809f233614bc770897318fa05d46168be683f7033448d825b123d07e60fd81f904ee09d42c4468d81be426a330c92d099e22da12ed21521ce097231cc50d21bd069e36f875b24aa069c8de46378a42142c47146078db61b7436f923a8b7707840ed88ba8a9323d460188b08a2f24fc285893a896b15dc2b285730ada22c2178c0ad0c69077677084d8836b15dc0f885650ae615b47708129062a12d2094c1f11dc215dc2b285730ada45cc25a40ef8436088476040cd8a2e04a40da81dd03de188413080cd0ece098c07780cd0c0e15dc2b285730ada22c40f681ef19f2027c92d41dd825206d413181ef0c420984066851701de077c2dd81ed129223bc67c809f23ae1e3442281ef04c607b44778cf91c52188431f85290ea60bc44af40ef83be07b497e845101de0bac3c681dd108a18dc301895f0eb20bc617885488c6f23bc0f689451c52029c312cdd51af2371a28bc129036a188413188a30c4a22ac8698d450c06229c28b88a88c4b098c45190d30a3222a2260c4c1103d14a63b591e8836b04a42b985bb003a06d41f781ed0aca003c317860b23be03e47ad862488a314a40f6808b03da1142294c1ed0116086c1108eb8889322ec25b8950836b06d431742f18a3225320dac5650ae606d417886090a120d2409480dd17f21cdc3a281f103da159405f81e30a5605d407f842b034a1afc15c926b08920b8c444808a894f085c77742f1836a14a409480dd17f2009c2848343017e078c0ba86be836b04a406e8bf90e7e184c0f685650ae607bc0da8661017e078c34682f11262256447789550ec618dc67c88670c121f94013852f1236482c35f863912450bc609480dd17f206d433080bf03c603fc00e85730b760fcc2b2800f21a6141478384270c12009c35f81bb0c72424c3a281ed078e0f0c25383170b0625d417886348d7f00840078bac8d1b07c40f78c428cc304a406e8bf90c26198433490d28cc3256446e89550a1a075453e41b583da06d404f80f9017e1984343c4150cd319a4471850711c119a6286851b12f1198609480dd17f2141429a802721a6256446e8955129a246c0b58763194106d62f1801d0ae604a42dd83f3084a109c33080dd17f219a40da466f804e0d0a334c565001e424c09480dd17f21d142bb806701fa0f0c88386690a5e178c0948bf90e961cdc3a2835903da07bc224819512ea07340568b2f027623bc4578f0f120d19a609480dd17f207b429a87230a3e25d44c346618bc600742b981290b760fcc2b2800f0cc2109c2129093078e04a406e8bf9036b07b407f81e3036a14d498e8027062d1986255809f017e198425593068cc3256446e8f0912a9197e07c926b08490c0e77d8577004244e446e894d117625441818954889315dc2b284490d9d06d60f881ef036606d4606463983e207bc0dd81bd181918be00b81ed001e01d48ef455383da106c2a98d288c4b07b42b2857303de182c67c88f68c0f0c345d545bb81d218ac5fc45a7905a4562181c127109504a609488d7121e0c0c8b38912860716ec45941299166181c1a0890b0606243c312835b0fea1e7c0f887671226130c09481ad0c5e245409e85a68c0f245c303890e8c4b243c0ec88b28c0f22cc91189128607243c18188b28b77130c48945a79dc22432284c17f0a1115d631282608ae3128c36a869f062d15ae267872e85130a2419c456382da1b8419382570f921faa2abc21d04463aea2a2c0110eda3d52248c6bf0aae12420d6c4b70359150e36086c70ea1147e3a287370d9d06ae34d85ac80333a6c7b481ab003107763b381dc85370a6c6db451188f61194814446188ee11d4230902e8a1f2f0470a8b6e8a1307c40f786f3067113ee290870880d7140c27e86e70a750046035801089cb162c1bd44cb99be4b7c51844a38eda1b3a247cf5f1b15110e34f923886d31a5c1b4443f8e3e183a035c06b260d10de3b49302885f0ac436844218d0e4332205cd2d1a6d0f561a6816b15c10ec634f82e686df1d642a3436d8cc2197c435436b8d120cf434141a7834e1a321b4c4431b1d09b62c086ff0b461ec20ebc75f10f507461258df8835b) (ReplayFast.packedGroup 6 0x12dc333413181aa00a4125824d0192033412c826504ce050c1a485090cd214d471582171bb10326066825904ca099c0a181ed003a003c06480f91a7e180c3434029819a09640e482650052099c0a18129057603540db81ed026203e40a9831d036a3c842ab8d5282a7033412c826504ce050c00e800f0192147c294815e826316ec15d82b905d60334116822f03da07dc0da8449063a04c41ad876d0d9e08243fa868f1b761efc3ee824f044e0b5c0a9830283ef16ec14b80cd03e207b40f78b2f1e423aec76f8e451e4a178c2ab820b020615fc3228303008a042c1b1848d113d072609480cd01aa08b401481b7002e07b4007931d00ea03e439781ed039202b420b844905ea04c20e4c0cd03da3ba475981b5041204c2094c01703da003c0c4931d025201d407c872e8313033412c818904c904a606680d5045a04a420b81c9116e0c1c48c41c985f60bbc45a4131916e12dc4954129801e005c0f6931d00ea00a4066825904ce03340f68eb304123ba4010800f028604c40948e3b116e246409288d881ab005c0f681ef001e154c03a80f901aa062439781c91d8d06260668259051a050c13340d5805203340f881ed03de03547578ed11d8a3b340e482091d8e0ae415d8e3707ae3b4a06ac029001e005c2a9807501aa141414b8079075603e40db80cd03de07dc39782b90576062410482171f4606d43d88448831307c40f78f3f1e763d0c6e890c31c9e3cc423f864504a243d47a08f350e4a10647d240d58aa603e4066825903de181c06a872f0572099c0a18f39019a07bc10482171f46397c6f381b50312236206ac1ed03de3b2a014c1b7019a096400b81ed03de003c228826704ca15540a1828d057200a42a980f900f20f1c06a83490ed6009c31f87250c0e18dc34482171d951a260f881ef1e6a3d0c6e88e4f10da3cc231bc1f103de3e4c72f8f7f1bce21b47d5460783da07bc7d38f3d042e3b3a06ac0cd04b20994133800f002e01e41e28c83078e03e40a1828d004200742b98321067a142406a830311a6178c2f683f3084a23022a9c1ef03da4c5c6ae8d46851b0044066825904ce15dc0f88565062e0c7c1a1834b0d3e47fc17481c70db100a6066825904ca099c0a1801d001e00a4064828d06920d4e0138528851b00a419e815f819a096413280f904ce050c3434029819a08b412c845104ca099c0a182eb095606dc0f68029049a092c181841b0aa6199c19e850901a900a622882b9019a08b412c826504ce050c0db81ed03de057c0148553042a34fc31d923703620c0c1a9833d0a123e941468419082a18dc473850d13110a360f881ef06721cf4174831d0d5a07b469f833d1f4a142415c82970aaa033400b856d051a257c4aa88dd0a2a248c20a820901be3afc7588eb51d8630f41d48b4519850d4e1a488db0a5202a449a428d83b20ae42aa82eb095615dc0f8802103da07bc19e85090672117c39e86db05d20c7435686890d7a0a344bf863723790c0e45c88ad11760cf428481d311a6233428a915282bf0334116825904ca099c0a182eb0956019c333833d0a12035445688d3119a22ec0e9851505a2093c8a940d5819a09641328267001e005c03c83c51906019c0a182eb09560d4c0f883030d5a0c740af813b027e0ba44b8898512a2260434786190eb639ac06a415f819a0d4c3c886bd0d22257c4aa88dd1292181c3aa816b039e057a181c06705d612ac34486bd0a6a0c0a3c8c9851be62542344c13d027e260c18a892a8ccf24e445c89310cc304fc35e441783e207bc8b982e105c606ec39e8339127a0c4c45c41c983da07bc3e741b7819a15dc0f88021002e07b42b281ef001e3b840db8317263a072403a80f900f21cbc1e384d30d12479c20b8209116e24644968929164a199c07644178aca15dc34481ed1d6630f459288c48393003c00b81ed263a01d407c872f00f206dc0f88ee1019a09642bb802103de099c0a1877b0262222471d8ee91daa3acc77687b90412449c1eb80ec836f07c477080cd04b2005c0f6800f036e1e8c98e807501f201e439782670ef622247748eb3041219820dbc1f11dc2005c0f6800f036e4c7403a80f900f21cbc26980cd04b207c401081ed001e099c44481431d661ee4099820911261e420dbc1f11dc214fc06682590576099c132831d02861db434e8dcd16861a1c01391ad1686050c0f6800f082a19a43738c21019e1c9c0db81c90a02105c07f468783da0d2428485350d0d1f3e757821b1da11ee60f681ef1ac11e8e0f88ee1019a096415d87a304cd1ed617082e303761cf419c47b1925622dc25b91488f473a2c18e425b84b610923cac03506ed1e46494892f1246488c45b478d98fe31ac10d8c4c8f17086c684477b8d3a134c91c472f83de1cbc11082131bb6092c79f472f83de1ca638f824b1e66085c7c5471f9ba6085c6fd40cf837e033a381c1f12165144626c83ce88ef11dc28840a588d2029206fc0df22a11bfe29f8f4c8df712cc1c6428982ee0a22363c2c723051afe2d5902c8b1f046c81140db8b1e036a141c1450505162634c8d8081cb004412c80cd01c9152e0188e508a93075457e45178bb242d2193c1cf21a909de0e9911684eb0bdc3ed425b8856094e29583f28287050c05f81ed003a42dc8ef41438286078c0fd81ed03de34d422891df25fa03d4129895f0c0e)) (q (ReplayFast.packedGroup 6 0x141c06881f5132d0346283802b024614f42a080d103ea2ca2068c505038206e40d681a5013e034417285070056048c29e81f516190a7e1fb8505038206e40d681a5017e027c1ff8431059e00ac1fb8505038206e40d681a5017e027c0918541053e07d4584429f8ece0a7c5938a3713290a7e14f8299230e1fe43f8878f0fca433422b91d7135a0cfc4cf445797a20cfc5af44318056048c29e850b03ea2cb21ffc53d0a822f3c4d480d117060b963b3925a859f06b4293402b8a0a07040dc81ad034a00ac15892cb05760acc1a08d090a4e320410b81c70e8e0b9429e8c4b18c2313c23682cf16ae142c5aa42ed8b1645dc84a402b835a149c176845707fe00e4015803719ae0f1c5f782b70f6d0ffe22b8d0f05da10c414b8505038206e40d681a503060fdc1fa859b19ae10741e38d0907fe1e5c43b87b7056e0a9c1ec90a50b690ffe14b87390a7e1d1c1ff459b852e1ce429f8747215220243cc83ff825e13641ff82a70da1115e22082ec886306b4210c527090a343a176c2ed0e721d1c36743ff8a7e14f408084590b950f6632086430c8a44f465542ed85da0a9c15b8297035a060c29f885d1a3a30e46328cad090a00dc081812f0f261f4c18e82cd0f510bb61a081ad0e7214fc3a3853d0da6217468e8c39090a34241ec8bdd0a162f920d6c19d0d6106a60588c1a8247048c29e8507035a2a2c17681a915510bb629f853d15ad06b61a082728353048c256830119d5048e29e8acf0a162b541fb8505037207042a08ac9154a1d9c09181a5013e02fc51b899282472a9429f8acd06822a243b3833f153a1b840f081a91526071c3a38123035a0b941388420835b14fc56682eb230e1fd43cf81ad138d09ce28c850715b906a634b82ed04e606a41ae43f787ee0ffa201c34f01ae10c48db43f787ee0d0430843f78a7a0fdc31785a907fe14142a086390806043462984570c0e318494a92e721da11a46378c471816093c55e44578a7e14f496492c508ae1dfa086c1b9038207fc08681a488070ffc1fb85050e821ce429e872d0b3618dc62c8727259642446308403185518e631c850703ea2b0231cc1f5157918de0dc81c1251a462c0d2463196e6142c5bc462f9642141c58e461187ee14f42d446078a7a3184629863118b117de87b8a1709862ee22d4c5a90a32141c5e345cd8b9a28622ddc4b72115138e2718a6f0a1629a22d4cbc10a162eea271c50d0a422f1a201c4e308da2eea1ffc3f70a7a0ff61fe851b26190ff6534850714cd0fde2018cf307ee335c1fe840319e60ffc9468c1888074a5420144098cb6054a1fec4031a160ff467944038a7a1504876872d080633842048c148807100c2028c248b4f25bc3c6457f8c7a3af22bcc5fb0c02054a2bbc03d23e915ce28e883c8adb19fc33b815288e30414238844a8aaf162c24084030e021ddc43f45538dce38d2291c4bd22f5123629581750919142673d8e96817314ac05c83e5084501860318060896b07dc0d2449182de0692246c1e32249039e073802488e71d6c2f690b886df1b742858851107e0dba228c7450e6e1b42224c4ad260d106e026926e882f16a466c43d38b4e0da2008c01121f104560088114860700443774179802205e20b7c01102dd0b460088c628537004443e428d8022309a13bc011160509a60088990846b0044424422f80222fd2105c011249907ee008923e83f3004470041f7802247da0e4c01122dd06de0089154836b0044882418d802243a2065c01101950626008908682bf00443084025802200920a9c0110af1050e09f87670a4504a601a837b080a3e72064c0370c8a0a6a034c0cd04b2099403480290aee15942b9856d01920bec45840c9805204a406480eb02a623b40348c7f019a096413388ef028607ec46a876b004e074c1ad87f50ff21fc43ee87ef0f9a491466488ff11f614fc1ca8f2711e6057c37387510d3a241c2de8f6482bf0f4c48186e10c71054e066833b067a142446a8909120623bc0e98c870a2a0b448a9816b0ff21fc43d387ef0f9a06348d28cc9006217da064c0690052033412c88e905de099c13288ef02860d0c46a850903a6240c1ad815f0ff101a60948029002e003c475815311d2062406488af060e07e40e488a100ea01a20a9c02903e223ac77088ff019a096425a81f7120e07e40a9826480d301a46af415380520c4c25e814311aa23bc0e7847311f904a60db8153019a082401481f1096a18bc475812911de07dc0da82e1120e04ec91b80671ac907ee0a1834883f3033412c826683ef07c418a9172836f054c0668209005207c400b81ed001e23ac474818922e603244578b25036e072403a931c8393050c1a141b7819a082447580c911da07c48b98907115e3b8447f889d041607b40f789050b721d747c58fb91bf63bb42488235010a07e20afc7a704ee23f20a9c0cd041200a4475815f031200a447481f1019a09642bb801703da159400e800f22e622bc0a98075114209a40608cd100d207ec3428d3a82bf033412c812904ca054e0f6813181f24c72094c02903e2033410488eb1dc223fc457813f05d60c544778907036a07646b28691043a1d3a06acdbb1d82093c75740458206191402240c983e207bc3da4029819a09640f681b701aa08b409481c905d6099c13281430052093412583030192106c098833d1272) (ReplayFast.packedGroup 6 0x324458c447183c606d2135c0e504c107a60de90eb1fe2188c21e40578b1600d432283630206121c854826b053a115c3ff8805039e43d40c287d310ca329413e8671027a1b7c3aa8709245221d40f480570f59119e3218470866b0cd40594465853a329222bc4870ffa448c2724445888a115c75184811cfd115e234846b1d11111674e8eaa805700ac2e44441812e02ca218c431156e2ac42f38aba82e30a8c0b844319cca2e6c2f68bb28843164444090410c92192c1e0860884171a7426986d6823f1aa40a68a4d023e0094105817b016501863a285ab0d1a0e92003c00700c1105e00391f487ff001c2bb43f7800e105a1ecc00709690f06003857e8767001c2a14389800e173a1bdc00709e50dde003904686cf001c8ae433f800e3ea2172c00723f10b3e0038fd28583001c81c42bf800e3dba15ec0071ee50aae0039308853f001c6d64271800e259a102c0070ca1063e003818e83ef001c67b41d5800e390a0e6c00716c5072e00386d88373001c3294055800e01520cbc007032d06d60039224823b001c08e41a9800e07da02dc00700b5068600388948283001c0da4111800e432a086c0070221031600387508167001c0e640b1800e194405940a3895a27fa028c7210145013e0038061074900ae91884e2800f00ac1028006805700ac68140078056340c00381a1227e1ab40278cff25964b249628d0f057a30d2027cd09009e343c3988c81043632fa027d13f0d5a001c0d0846f0c864c4c87a881300763172015c04f0056122c67f804f0056001c1d681a125964b249628d0f195230d4322826b097a4c4a027cce7009e342464081b925e2157460c8217219e3172027cd091902001c2c083b70372027c01a80b1009e0dec40288650436085c06292f10aba32fc62e919900a20aa46878825195103166848c81042e31546848c81000e0edc2c08035013e013c1bd821b196a201443280b1095606e40d087390e8e01443678cef0d66209407882a9194500ae29f802b10b9013e0038371053e118c2e092cb035100ae02784ab0e7214fc3a380c5021a288c0ed86cf0a7e00ac32e867d17b249243ac86dd2405043606284ab000e0dc439c8747053e118c2e092cb186e0b0436b40c58396130c138404f8a7e14f4516853f0a7a130c5e94007837200ac6838cd70086216466b802b1a0e03142068141000e343c6858cf31a0616142e2810d009e33fa0a0ccd725f606e2086c00719ae343c0dc92ef19ce122c2328d090956001c68787390a7e1d1c35986cf17ad013e0dc92ef19ce0d8c0d092c9258a135461a83d91952340c0f58d09009e156c90440c599ae1ce40038747018a1b3c0d08d09021a343c35980f10056341c29e8f4b0a61043666b8d03018b40240dc4059a2020312003c059000e336c29f885d000e342464081b90e721d1c36b821700a2314a02cc00719021cc43c58cb2800f4b2c0dc926d19fe340c0dc92ef19ce06e40158d072522010c2cb83891a12424c60c80b108ce04141b380311902079c1d581a10a7e043402c848b03aa203c0038b2b19521e6404382ab028232e215ec3d9262506e65fe81b9057e342214fc5c1053e339462084632592345a14fc5c108f611946348c3084e3068429f8b2b096e072a135c58b053d06e60dc8d088397068429f89dd095a277a0dccc81043a06e4640821b17ed071e15b834a8373067c955874b03961ce40dc863f01fe09ba0e0c5c9161106861358297235609ac0d082970e96072c39c81b90c7e09bc0ff8e8f01fd06860d087470e721b4415e853f0396071c0dc81c110ba136466341a1857a342464081a1042e313a0d0c2bd0342327c32782970e8e071c1738291001a497a0d0c1a104e2342415e829d19a60a646278c810b320a5c8cc82bd043a2fda138c271052e071c3a382e9062d07561d981d48343149c0158d07034217d215ec78b19010a7e14e8e5a83ab122c086880d24e106b6183830113ed054601c812f22460dda086c48b072503468548039180900ae0ea810d0e623204684821b021a32043a381c705ce07542558d09009e05440d680d100560fdc1fa853f1966160426c82bd09ae1ab433e83ab026a0dd4293880114921dd42df8763043a440a0eac53f03aa21741678c81038e34240e581b903820a7a167c2cf03aa3204684853f043a21745ff42cf83aa04346408d090a7e014410b885d18c9075608687390e8e1b5c0ea805104d73204684821718b9075639c87470dae0344086867b19023424954826a82a304340ea8d091902086c10e826b02a22fda15ec1ad00564b5a0eacd091902085c08681d500a231720eacc811a1207540e581c70e7214fc0dc81c10e8e1b5c42e829f8436331a135d2ff1469075689f810d24da11041e0874b0e8e16b41fb80d10a7a00ac33485050d9600442fe81d5084e0acc98e41d58e9614a40e581b925ce0af413080ff04d506b608681ad08da00ac7b18526835b1abc086c7390e821414068810d0e4d034601581ad01a24ba20d6c5070a7a048e28d851914fd0436086844519fe4b24210410d8bc600ac1fb853d0a8203449748603021a29c453b86151812201a086c02b01a24ba41fb86030bc614f42a0850d03aa2f3c5ed86151572201a068c02b0a7a14848dd402b81a2317401585050219034614f802b07ee14140e081b9035a069405f81230a7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7405585ef09c2060c28a85371e2522ee70f8fc31e2a093c86c8f9b20a63a3c156842505c60bf47fb48b99152419410b8f66916f383c1118d309157094469982231c3d22a61288e1f042e375205bc0b7115622a488e8f16915322ac81d83ab19ea010445448ab915626ac45ad11d110e3544457c3b51e2922ae457911d115522ce2af9092915f22bc89948b19c1e093c7cb48af80820eac454ce8f1c5a222418540b783e633e44579053115202da457d03b115b07cc128888722ca34ca455ccf911530eac68882450abe0e1a05bc4252026122c1d584dd01ee0c2c98f831e80cb019405b48a783120c72452c2a703b9228e189830d16d522861a58349054e126a44fcd11113b06243db48999ade09346a848959a9e09346b6488f8a6a4632446c2091691222e5cc84b71411221e78182511c1521fe7f08def049e3e0a43ecf871bea093c7fc487b9ad6362c1278d2e90f31aa46498111149921d65978a0d0d521eda437cc2f10b921ae1ab81530d4606e4171486991120c7441a48678b922c1a431cf1120ba094470d486184a23f8242ccee71bea09447fc485599d627dc64c8b6c83ef1db4367874903ed21461288f209097089410f8d491093372c1278ed08b6b001c2da80b283ef1db43678e8b03ed2116354814d05ce0aa477043a187420e8c2ae92b490733e24802824f1bf107de39e81f6901b20e41ab86bf065e203219bc357029a1aa40598337018920fe7708a0c90730d5c12182cf0bba1fca41bcf21044a354a41acd59106a093c43148359b8209346ef424184820cbc027482d833e19e2415c28b1a3d090612182410ace48ca414c7130ba2183a412c76d0e2617fc33387f0903f05340da481da59e26cc4fb91531425133e5a48a09173a2d9409e84cf0d79206e41e8b6e903333ac5b2481783c60cec16748138692499c1a5477f807a44043bf479f812e33723bfc8390325034624380d08ddb0d2c3cf834889f7078c1a44327864e1d7c89584fa873b0e74229828e85b71dfc2ac82db0671190e171888883970d5419e81ca816302c4062455986aa031408886ec889715648a79270820b04147de8ff3201640040818b610c8e4272082c813020a190c225882910421f5c43990811f7642947db48139ffe3ecc7fe81030c8a429484f90808d0f1a1c1674811a42e1a2493e80d9016505660ac80888fe30a3436747ef80be13c63b587f10189060619984f103011e7e153833880af3f1c24590431c36340480e905f00ae3a4228bd27d0a2e199a0b1d2cf02c61e7c42190d714b51afe2ee87ee89371bcc6e143e3884a10ac1f1853487ff19146df40b980360f1c36584d3017211641174193807a064c1ff42878d7e126c1e440b7816e02fc012834902ee0a1a28bd2170a2e1b4e00986d2901f1a248d787ef101b02cc3f9c2dd01891fc61fb83a70d4207223f7c331048515ae19c83488a7b0f8484d449f960e27e45bb81db0ad5072e1a583430a7a17e435181ca886b127c21a80b28fd7123437a47db83c6069216ac7150dce0b5444c471d8e2a1c723e7c5ff0e261f3635180c48f730c542b686d08cdf19bc1a447ad8f5a0f2a3dbc2e705d20a9c18f46ef83fe457c867833b0ddd1ed628f85830ada0c5a3d8c56d0d9d1eb61e884d325b51e9e3b481d48f47188412c80cd06b21db414680c48f2712ac95e479193ee2dac5b689b716cd1e3e24184448f1b11142438f5c850f0a1c19c478b8e7a44343bfc5d10ddb1bb40a94777a07e1a940a942a39cd20a8c8c08f248eb721747fa40a381461d564fe84b717011d461cd85ac8147130c051474f982e0ddc00c474ba00e3ed47f38e73198a015c7ed447394f238545f2423997ba2e1c5df823908e62f923a3c35907ee43ca3a0c4e925c90486090815f10b91ce608e91388e3b1c7406247318a763bfc212472f8e5e1cc424184851fc51cc67ee848720151cbe8508e6d090239d223cc47d08fe11e481e471b87ee0e9229ec34306961c6c29e8d928d471a9c35181528e5b064419f4709860605e428047018ed2096406686c3057e004237dc259019a0ca411e856d0595177e2ef8e090ada3f32377c55f10551b76059903f029d1b6636186c901891b4e00d814e8a8304542a046b1818a0ce40dc86aa8d5f126c062468f8e421eea344c32f012e1e6a343c32f016506f60de81c301ca34e48794685867a3822334c7130e360312333c6c50d9a0312329c7a10abe433a328c543016518e624b86aa8c6f009c8f9449f80c6127a317c76d0ada188e14686d086cf0e241b3860e8c230f2c24c83d0818317cc809408d811a0302136c4870c8a09b2303cdaf1bd237bc6fb81031b2e05422fec0132505172e2e586088beb124c03585328bcf1cf439986d08bb7072c86385308b9f053c059443f8b2210fa2e5c28d028117060c781528b6b12641d145a9a4721b542c8828c8b3705bc059458b81f603cc059457f83c605cc0d2457785ee12cc4ec438d937a26e44e089c5071a27222add15701e1150e08b814e8a834a1c165453f896e385217bcb0b13be0bdc57f453d83720a42064cd0d194e316c0648c3289ef176c1f940cf89ee033a27cc4f907e5149e56d8abb15962a1437d8a9881630c0c05844f382f60092151ce6905460a647e844e587ca13f2271c5210a16298226ac17b02ee009224fc49f23d512d604c83f08917) (ReplayFast.packedGroup 6 0x56c12e82eb0da2145205bce2f0007000c082911d110d000e0f9826301ae18fc07a80fd0c361d3439f87450c5a02dc3568105223a123c0968003047215f42d185bf10ae1dcc13f824d068a31d46a6834b20320cac6dd81b500b60e4c16c8ed8849b168c1b182bb054e094c126866b07fe373a13fc745091e1d3439f8251049e3abc1c9848904fe0d1463a834b20320cac0da805b05b2053a13fc48f05764be4367400380864474356826301ea03f430e861b0e9a1d1431680eb03de4a0c917807f0036025c688832101660f1c25187b50ada165c16682d9026e202c0a983f50c820d2c0c1862504a23c542be85a30b7e215c42d87d30f0e02ac001803104fe38e2082c0b701ae18fc15a810519f10ad613180d70c7e186c05b82b503e603d407e861d0e9a1d1464181ef0456414c941922f084a404c005801b012e0f5405983c909a612ac36987b921b204dc8b4834b22e615fc17585550a0a0f6a15ac12d020b056c7478450816f098c06b863f020a02da129c3b51b7908e6424816b849a09446f3410581ea03f43a6874502d6094a05bc2631906035c31f81f3056a3a3c3a280b701ea03f4082887d085a4362082d0d902b61d3439f87450456414c941927f084a404c04b80f701660f541e484ab06420a5c15682c306760b8c29d92cf0da614043978489092a08e45338f71142a04143af8fc487ab0f545ca42b58c5a098c06b863f03e61d1405b88b9083e0ad48298cf8856b3334075842507b907ce13180d70c7e186c01380f501fa18740f982b509f60f1c2b88029002113ee3a2848f008600a400886cf00f20c5c935805d0ac2347a247c6d124da1b5a15ad0d90e8a22a466682b519f20bac86c874d0e8a07bc8298011084a1b3c3e184ab0a0a0af48b483db9496219a1dac2171ba10ad63688069002107ce01390d90e8a0c7c12988a9199a07cc8298835111210cc42e83da83e7109407b8858825b0eac6898cf881af1cd43b680d701f207cc6cf82b5223a04b483242b58446067c69f4223879640ec11181ff20ca20b4467821d1ea1088e1118f2b044a3bba111c223043e40320f9c0d701f21db439a8263056a07cc1da8d99033e44741e581ff105a102e4678fe9043a3d1a1dac3b5112a3c0c12682231f2d0ace7cd824d1e2907ce13187350e661cec3b5876d01ae03e4032819f04c61cd439d876b0eda035c07c8733076a019497e81f284db06ec37680b50176229a0f9c19f113101961da82b503e609b4032911d0565019615a83b503e609b41e580290816123c2c5804703fe0194674448f808e07fc0dd848f09f602d429bc2ad0ad513ee0af89a309ba3fd2247c1ff105a233a205c1f305673c541128ee684db09b488e889884db102c1e58363113207fc15982ad05860b8c4678d5f1ad635f46c68d751a7a079c136440b9aae362488e81ff07960ab417188ce83e709340f98223043e3e2a0f9c24d03e6123c1108d70876b194c8ef42b5875626ac024911d056a22cc3d042b5856a3e541268f02856b0ad412688af11310ad644c83b51f35035e06b911d056a34fc20582b501ae4474131876b0eda33e427d85371e0a353c10e8eb68a6f094445b44fba46e22ac1b1873b1e2a15f42d190531e1617142608edb063e153414b82b9102e3c647208349008b0c84022440b856a035c88e82630e6a1cec3b5876d09f6102c425883489f748dc88e88590fb2130619484fb059d0f5e2a682b9054e130429b824b1c6636e41eb8dec8a6f3e047d683d71cc113067258f2f07ae3b8a15ac2630e761db406b80fd01ea05ac15a435f89aa0d220b5d11d02d61a1c67c416b8086447402e831d00f205341e3816a856b1cd4129d11d10b222240218e2d111244741e38c2f02d7217443140d784c6320c39a876b0eda02dc45c80d702d63c5c1e59237056a208c129842520262e745b28b9f03c20d7c3fc884709822e5a15ac3cb05ce233c7fc416b82d6145412ece8f1ff105ae45c8f1681af098c64187350e661dac3b680b702d609740d880d720a60f2c91b8537056a152443d8dfb0b8f08746e94537a0a60f2c91b82b50a6e15264118253856e16bc95481c7068a002c2af857f04a60fba29bc24f1ad63e2c10e8f32856b0bac17388ce84bb098c64187330ed61db439a80b702d606c406b9053079648dc43484df10e9035e1e5842520262e7457b8b65173e2e5406b861907aa08ac127822d04ba2d7410483391b2a2d2414082b516221994711416b84c61db439a816b110e14dc82988b10a9214547478df08a93093c79b8e8f04363e1229bd013084a03dc7478fe482d718b4131873b0ed61db439a80b711721d4c0b5426d8b8e09b228ad0d905d610b633c888887b7136459743d595ee2d945cf91cf21ce0d7a0b5c8bb02d6414c67c90d91d1e0ab4171836d911221f20b5c57d06c603d407e80eb084a404c1ee815b21b2055c2af816b1c0638447118dd50b8a079c10d8df510460aa46d9826d1bd505ae2129013049e05ac79c8e8f043621f20b5c15b01d6091403f8097016604ec07b836d07aa00d40b543d59d1e3f5a0b5c5a30afa0de43ff88091002200c84c87890eea217c05585bf03064b3c0b5436d9d1e3faa0b5c18306c617141ed8e4d0bde10b4270816b07aa145429b894320c60db42a443dd9b8e3bd4785803506f2171404387ff1012200c84c878910be)) (q (ReplayFast.packedGroup 6 0xc2c7c387ef1826092c6264023800634445a1844f01f203f431e863b00ce01e402f805d1906315c0988357113e31cc02d86a70d520724011818a8473400c6e342239bd6092c7be418b907e1374245818b209640cc7ab82171df1062e5cc8b9d14122d9409f8d6480471aa41ab8d7b06560abc1588349032a05d426f874f0f26008c5dc84b9172d04c607c8263063a2224580830b025b2bdc5a48b9d1412030c5b2412184d2009408e822e81e72f045b78a6703162efa022c5351e0d000e06b804500061db407980472502067c36840fb8d9e0aec2c1404f800e1eb402740f3808a03e48ef40918092001c376906d14a5019627192cd14c9012639d874d0c7d000e032831f063a012402280d700064c7c3db806320da18fc399876b005209b2032c04501f2035c001806503da433c023855d1b4610cc173827700c6024479383a880cb04c40224049808a03ec0798263000649d402480630d0d0126131804524ea03e40f7808f00ca1e842b380f323da000c1d4804901f61a1a024c15f00921842032c04504c61e8493a856701e6023c8f680fb0482000a022c00300ca1db4871863f01de01943b6863f0c3a186c871804501ae000c69f911d02421b4409687ad176d03be30e861b0eda03f402f8dc525b601cc1e2820b1b9a03bc2b28c9305760c5a077c74d0ada047c3da406580ca03bc10ac2b7063d03be032804501ae3fe444482e705c648dc04bc2ad21b1019602280d70006025c18e831f059a03bc03282151a920f5c59783c509b9019604b831d01ae019410ad2370f6d0196131905301de01140018065078a0f0c2129013178a394a077c097063e035c98f4097808a025c6a480ef1069025e06b82630006025c1739237008a414c03283c3084a404c07b84d0812f011444484d0808b035c0018045012e1db4871863f0c36187409086d10d9e085409683a8842b134c1d2812d801216ba090c1ed0b3215b410040d78e6a338a04bc045223a025c001812101ae0e8426c83d081af025c91b804521c6035c39a82e705d20aa418f4121812e48dc022911d00060854111812d07a2125c0904223812e48dc02290e30e6a048606b82e7108a0c7a06bc0d70241085606b80970362439491b804500120734101908f224214dc3b580270c7d04b606b804500060e942ae8201108a048618e836c81af025c022911d0006098c8298f2701ae0f4409682150752134c09042158012004c8558202825b15742b38c2304050486022911d04c6414c809842501ee025c06b83d10956478c93f81b121ca000c422849709260c74571812d048a46bc00580ff04064a040f191210bea0b248608120825b44742af856f0342080c341853100961f6c090c3650a1e299a06bc045223a098c8299013084a3c9c8f1809721ca000c1d0884501ae1db452c863f0bfa1c6a06bc0f7063a4c82061c20904e9025e022911d03da000c07e80f500be055c020855d0abe035c83683a90c7e3c9c39d876b012e02cc0b781790185025e001805f01ae41b431f8735008a055c2ae815b00824a641e29073012e03d407e81211d1e19e486c41218376000c836863f0e7607b418e88890da6150c0a7833f1072015409040d7808a055c2ae800300be056c0f6911d00824a641e290730756025c890857b21b203d407e80eb108a0c744449011107221fc1fc847b06ea20243c4812d0c7e1d143a6802701ae02cc252816f023a13cc337412d83da1cd439d876b01ae02cc252816f023a13cc1a440d783da06ec24e815f00fe0a5c15682c30a6e060c30380350155030e04c888e812f055c2af855d21b2056c001805f01ea03f488e826320a649fc1228f27084a404c1aa809719620ea405983c5108a373424e831d11123fd40618c49177d01160968215025a48dc022861f0c361cdc3a2800304c607bc9418013176e4b6c06b87ad09a61b3c2cb910a81af04b41318045245e48dc3a280d6825b011430f861d0c361d3439b874504c6000c07e80f51b8a017c03983c507864b6c09682230b061b3c15d831710f2159408f422390d20534111412d8e9a07bc8299283084a404c04b80b3029a1ed417e831d0115011631f87350eda011491b812d04471edc434412d84c618fc39a873b0ed61db40229237263a130499a404599f2000c07e863f0eda1cec39a826320a6019479383c50786107c212901301ee04b40458223063e0a5c829805f0a9a4c7c15382b907522f1476f85670b3e3be47928e451e1a090c1b085c50089088e18f8251042e375c98f8bc4825b04b418e8223178a053405b82ce84472144713412da1fe37ea06bc779016f0b9c89d82e880cb000c13190531e4e32c42b38d128007000c07c806501ae18fc05b911d219e16646cf819f0e8a114411140b7800603e469f806581ae18fc00180f9016e44740ff90cf13560f2c2cc806504721d1409642398e8a067c4168d7f08a2233a032c26301ae18fc00180f9016e433c2cc81ff004e1d3439f8745033e1144032412d833e20b4228840a816f000c07c80d70c7e098c05b931523b6226205bd1db0565000e00180b720ca367c10e8f66816f098c64180d70c7e000c05b8105a23a477a05bc0b70796477c082812d03e7387c699821d1ba904b61278d6f1f36087479c41058456414c8f184252026009c1ea40b7935622b445a40038006035c31f8745016e) (ReplayFast.packedGroup 6 0xc041848a04814b344422784f709f206a424690c70691008e40e8a0e803b03d407c80fd000618f431d82630046180c2fd8601003a103c2099053014a0d5c03486a30f6e0f040dd8149029a036c2b485ad025201cc1e2810f07ca446c19682e3063e153415c885d022a051c76f8f251b923c7c722886d1df1051e10b8f3b0496375a094c7b7029a05140dd813b06ae019c6888bf309ba28340d483d921060d2c1a4845f05020dac171801905d6045409485bd0ebe1e445878a0a825311cc5c341159f46389c1258f2081b71a8c4358559063e0d2415c87da814b01a407c800300460074207831d04c6414c4448253082618f431d80eb014a04a403983c501b6217431a40db875618042fd8603073615e435086ff073a156406d807f0692060c68d8205022904a6444831d003a098c82980f909be0712052c8890046000c00e841304c6414c20780f90c76320c052807100e60f24094802509b20a3c07985788253000c011801d081e03e4209826320a6222464180a50792136400e8099003601fc00180f90046103c209826320a6222418e830b04a6180c31e863b01d603cc0c5857906920d1435081830fb60b1c68d80db06f604563948dc11dd6349c09440a5863a180c31e863b1a223c1c05284dd01e6062c2bc8beb0691029668880a5141a06fa00ec003004618042fd80f501f203f431e863b04c6007408a8043028e01a4351889c828f04540dc8069028d06e60218e62828f000c01181150c0249ac444831d0006008c131863b0c7a03f407c80f5003a02943ad411580d2008c07c84230a0a000c131863b0c7a03f407a801d1e4e18042fd83f50bc604541ab86a30f6e06ec0a48189028a05340d48073074616b42bc818f0372137c3c98056822b008c07c800304c618ec31e80fd01ea0074301831d1112072c0388073004a05dc0a3811502be13620a3c1cb00e201cc00180230c06098c31d863d01fa03e407a801d004a05dc444831d242e18042fd83c9028e21740df4147828e114c3a480b283970c7444484df0006098c31d863d01fa03e407a8023003a485c0e2cc8d037f3e240e88ee88317180431e863b01e615e43508558814b180430180a5001203cc2bc86a10ab2128437f8541068903ce35285ac814b057c8e58e210d4215e200ec0030c0217ec301800b0026006c00e813924fa1e7c35f8811018a1a8c36e86d30d4a15e2011c003004601cc94e80a481e31a943a840a5804601cc03880f501fa000c052835700d2090408780f1013202cc0a681bf09b203ca0aac35709da1fcc0c540f38006174c30785910ac2006c95b807300e203e407e83c902aa0ea45e283e91fea117c18f85310572124400c80f2837f03f41ab80f5013202cc0a680f709b205520c5c35709da031416f83392562090a0aac00301364adc03880f907920ea41f4853110ba2da47d092eb1c49043e1ab8241004a06240bb80b281e33c9c0528357004601cc03880f501f203f4001863d0c76098c033801b003a090495b81390baa1e7c63886bf1022470419b880f0ac204ec1d483c9235203c458084ab021e07f431886bd0b99043e25585050a720cec8a4849f16f103c607c80f70472008c0388003014a0074120863d04c603d40398139238218ec07e8c710b220d5c2ea880f22d203c411082131eed03c6078833b05920b2a078c2a101db03c4189830f13ad029601180030c760c74444810f014a315c1ca8c83078a1d6a052c0f901fa008c038811311120c7400180a5021e174c307859101da15ec12983ab0c5a062c1e28ff508f63fdc77386b30076490440087750b7e07d40aa418b821e03e407e802300e2044c444831d000602942e9860f0b2215ec12980f50c7a18ec64183c9252602640df86d3031506fe03f83ab01d6346c44d81bf092a13b43798349030607f469381290e3e37020dfc6af1135043e07e802300e2044c00180a51f4a222418e807301ea03e431e863b027200940bb810e8317346c059417782de05dc1a4410f96024adc7d28115038a057c08b810f031620a42c880ed059619520c5c6b1018a0d143558649059504e604e816f02f60d22089c2630d7e062a052c889063a008c039807101ea03e407e80030c7617e43928713031602941ca8f2719060e5c08983f100520724012817908aa04e2089c6d3013232f446540a5863a094c392863d0c7606fc62b8029004a02942488113022e046c08accbd0165044e449834302ee364a052c115021a044c6608ccb189a32dc0528c9c837f1c942ff801b003a06fc949809922da092424881cb06864a1c449424984920d048f341bf803a006c04e81bf02de05ec1a182c10592224a129cf831bde092c772418b800618f431d82631c8e49f44089217018a0a1c36940238006008c098c5930709008e0018d11168603e40338023001200fc0988241256e094c18f82a71dc24a5c6418c57031509762c683af044609e43ea87d30f2e21cc3fe9265015216f470f4253991a137c178424186ae18f431d85f90f9d04c600182631a22485c22780fd0c7a18ec18e8241049a320c62b8130849b000c95b8cb11e4e174c1f8860f0ac2164412182950b1e0d5421a90c684870b2c24d83448483222418e800304c6344490b8b4301f218ec03387210bf21c943898241099e2c0462b83f11906081c3f781bf06aa04e42a083428483))) (q (q (ReplayFast.packedGroup 6 0x3d642d383b3037e029413f84228303098c00186010bf607bc93e86bf051a0f02058c01d0006003c30185fb005218043b680b1068a0d5403481138842188a058c00f003a00a400185fb01620f14300863b00d206ac31740b180d216a2014c0f9001e000c300802924d6003c13180030c0602c468892170496007400780030c0600a407e80f5016218ec333876d04c6344490b8b430d8a019c2fd81811906029433386cb0d8a12ac26b8113069605b61a2881f062d044e2118bed0db60bac18a827f069206fc2468195040a0a7c09d826902da0a8472b811304122bb2150c2790227044c899427f8676431c29a4181803a199c001800f04c6344490b80670c06017c61d80790d9612ac17584d70932124c059833303020d241a2848d062a09fc147ce571e36085c614427f84fe2d645c48af1167e2e0c116850b04123cf213fc27f166e2b9c8cd8b5484ff17241268a250a1628aa13cca0b16ce2d2c126c13d0d7902c607a80fd0052019c001800f0c0600740388073078a134c03480b124fa092e12692768163098c001863b0cce1afc30180b106960c5c172849102de043c209809c8163199c36d8c830d961b1425582eb0eda098c00186010c060ae418a85ad060615640588349092205bc2828413016604ec134816d0956092c12e8e5682db278c59a8b3d15ca2d040b681db080509761048ae915ea0f4c579424b89562d644fe8b7b17122bc459f8b8117060d3c0ed87590c321a5c1b7424985761082014c003003a003c30085fb0c0600a415d87a5084100a63b680290fe104662c887a50231003e8ef80f9001d088e1488c76832f4a8486d400f801e477a076c8290765003e00180ed00e64a7400741138226085c79c824b1ba9044e7cd824b1c3d003e07a80fd0006003c0cb8223022649f41244113832e000c31d801d0226164408cc8290db1044e001801d0eda003c7d2863b01fa03d40768197044601cc038811306960d1418b84910d3e176a089c0ed003a3734001876d001e03f407a819704460bac038826300ce0c54089825d0e7a1b6c41486cf029e12ac1e280b3002e320c09d86d30232315c134827916762bbc7038b6e84f308e413f8e5704f20a1e10b8a6b20cd09fe4fe91bf171109a635e85c90a0a1f6c27e89b284bb03b403880fd032e007418a81131b9a000c0078fa50c7603d411180730cce0f041e4838b21b63c9c12e8177813205dc012425d85d6019c05980170dda04643ed80190a0a09742e489fd167e2e040ed8a8c84bb434c3aa425396de17dc2e44223857249dc15e419781da01cc03880f501fa000c31d800f25864adc7d2801d0eda1dec02881970b223b244148f2707520f242d383b2832f00743bd8003001e4b0c3b686d10bce1d2434f811303220b2c63b41918b1e1942028d2c3256e3e9411185911d920b1c02886c718e204e493b8191032e0f62111c6d10e921a7c3968133821a04ca076c0f501fa000c00792b7003a1db413180671f4a178c688844f0262485c076873d0e8620a42e8857b0b221b4436782eb0956053c059813b1a42320c62b822303520b6416687b9068a0c84379825304ba09a40fa823884d32c6c58b8b130a262c1212eca090d7a2d92129c4cb14c6094c89983af1bc6121c12e425393b61af45834223816604ec25582eb089e019c3568317052e0a9c15c8017092a122442a913314c60ebc111864504a609a413cce0304963e42134c48724ca21cc43b88210f2e119c3fe80a91c31094e6f1848705d9053e199834902ea4462076c003003a1db41318d11242e04c422780fd0c76003c0ea814f078249dc076824d857209260448c8f0496316a0fecd0d090e30ca076c003026208c463f801d0eda098c90b800f25864adc7d286d11d920b1c044824d03fa33c4076414f803a1db4001863b03aa098c68892170262113c07a80fd001e4b0c2f187490d3a444c6418c57002e163c63b814f05721b1436c848b183e44e487d931900322e945d48b670a262e820a7c003003a1db4688863b03aa444c6418c570262053c360848b13ca2c047fa8a0909862e5a0a7c00f000600743b682631a22485c961863b03aa03f407a844f0e921a7400b858f18ee0b2c01f81910265005e02d85ce801f09a404f80030e2617fc2fc8721003a1db4124863b0f4e094c6e6800f0e921b4418b82b903ad003e062828d001e005c0108147029e162a129c0030e26007431d87a704d2027c2ff85f90e421db420882530da20f047ba831684d3000c38985ff0bf200743b682490c764394062825380520a32124c003003a1c4c12483570d3e0f02124c0030e4a17fc00e87130bf21e8c39086f70eda1ab407582491b9a18ec07e80290fe2188c1e383170572145c4128297256608c40448115048632541258c668493000c2ff801d0e2617e439287210dee1db435680eb168604c4311828d062e0ae414b83c1256608c404481151a0a090e1218483090230fa121c03506fa202440287990f1221942a58673187d07f6899824b191d075e946808883a329d41fe41cb8012051c00341c58a0e143453d40238db606fc19d86f3259e008c0e28b6b16da0c9c52841c586b61fe442381c509c646f20e2cbb5175e075c53241bf8fd60d220c5ce47242e004c1d4401d803a477a0a3cce9036104a61f08f26822b101468240ed911a2bda06dcb2501da) (ReplayFast.packedGroup 6 0x240e5814703c61bb2014c76d000e0bac001806904c603f407c80f500e201cc0dc83c7005218fc06b804914b2186c30e80fb0a3e1ed41a58345023e165c345864f036a31d4284880b0276414c21385050b9226fc5438aaf240a2a92014c069005249dc12485708053164c3b682bb0fe217ec779401580c217243ac8aae801f270c25b8abe800f003c18f800f06960d140b9835503c6001c3b690e30c7e187400a804f07950056003876d0c7e000c034800f062e438c1a28a59069605cc1aa81e305d6098c0338e8f01f203d403980ef016606241e4813b05b212ac67e8c770172414c8098090801f001c15b82bb054e003c00a806904c6035c52c83d1079600a4031c31d0f6e070c91b814904da1e84047856723da0ea200ac06904c61db46e690e30c7e01242ce83cb0f5a08bc009801500c6116494188a102ea0732011c9c3157e04fc048400f80d2001c15b82bb054e03f407a807100e6008c05a800e8177026401240b5914a0c72048c9c30d7a2a82030c5c9166626fa007c00701ae000c03482b705760a9c07e80f500e201cc011831d01f2019c15c83ab05d6098c1e4838b1dc21edc16484c70376051403080b5084a10ac09490530a0a0ea4048856917ce003a05ac9c315422afc56281d920f501866d390ef1b6a40d40b88f2280471db418a8dcd009218fc2ce8121045e1b4c44d82aa800f01a431d802324ee0d2c1a281e302e601841e883cb000e0c7c0f186c50cce0c5c19682e9038602d491b406180460d141a5817303c618f431d806904c603e407a807100e60c7c0da8317028a0b64087880d03aa126c09c8061082604dc3ed40618c7a01a495b92930f160f146414029892e4c7a011c0232556477a011c2b90c7a18ec034826301fa03e407a807100e6008c2fd860100c20f14014831d021e20343518139082602643ed83490b5a0b6a014c3c5190612ac300807300e203e415c863d0c760bac001806904c6134c18a86c50b5a15641a4816f0fb6123428285c9154e2a3c5528a8104ba00a2030c0230c0217ec039807101ea03e407e82a705760ae431e863b05d6000c034826307921fc418e8357021e203477086a3003604a409c84c7078202ec3fd841307ca15a43ed845f0162003e00c800e80470aec15c863d0c7601cc03880f501f203f4747826300063e9401183c51906018418e8357021e203409c85d325260acc450889b02aa1f6a030c2a705760ae403980711d1e1ab426980c90cce018441440c9846207f40644123a2922a82030c31509563e9415d82b900ce0bac33382bd029e005c059811d027609a45478aa51c0e2a02011c263256e4b0c7d282a705760ae431e863b00e601c407a80f901fa0bac00183c900460c74087880d1dc2006c09c84c70ff6174c15983e908be14c400c87db009700ac5524023a56e3e9415d82b900e601c407a80f901fa0bac13180030946373418a873d0e92436c0c58f270ba60acc00b86ed023a1f6c00c85050a12003e2e48aa48007000c01186030bf2048c00791852546439431e8595040244dc025800b001218ec88e81ed0b660adc03087250e2609041e084f111121ddc26f8c8313561cbc5068c571bf23fb45cb40f3914627dc1878a10804701840078003226e00249519185246e048c872863d0c76008c079829f09b6000c00791852546439401192370c7618f488e91370012012c091859504020adc03082ad05c222241dd80f3053e16cc10283650f22283413c8b4b174e282c438827481e708142b483a70d42137c25240238006003c88e91850b2a098c0918201056e44dc95192370016018415682e111120eec09683f50b6606c490b82970096003431d81ed0bc615e401185ad01e61cf429b818303c642245f3860709ba2834282874a8047003c0f68003223a46142ca82630246080415b9137254648dc0058061055a0b8444483bb025a15e42fd90e50c7a012c31d85e30b560fdc0df90c700460e7c783827f037d008e5068022825b222430785d3160204b2030c00f000644dc00492a3230a48dc005859504020adc15685b3024606c413192170c7a44740f686230da2179c1d885fb0ba6018419c89ab13ca2c047c38af7045a2d72091c00f223a000c95183d1230a439431e8595040218ec0f682b7024617e438982ed05fa0f02091c00f0006165410082b72546461491b82ad05c216cc31e81ed024617ec3118da28247003c88e800325460f2c1e8918521ca18f489b80090b2a4adc961860f0ba60e2479390db0c7102c609188070162498a091c50702450c9e0dd809d031105ee01a8f9d0f2902ee0dd817b0cae0ba205ac0b501760b2217ec77709b10bb62ff85f90c7a0a34311870d07810b3e2ea8d1282f705f40bd86f485930d5c0c480250166046c17442bd8ba6315c15986d301650ad61e490db07121ec2159c17909690aa634f83890f710a862908a5e84970bec5a341c5a29248548dc85e30ece1c140e28bdf0a3629fa0c0c7592295003e00791de8163143470a8bde814b0e7c641401f970227f45c4801f170500a692287e10fbe20c43e8836919922df200ec0bf03621f6a007c003001e18042fd8603003a1db4014818101622d0c31180a504130d2c1a28173225e2202052c01d0eda00a4001800f0c0217ec0588b43051a123c31185a90c0618bc163867709ae187407e80f901ea)) (q (ReplayFast.packedGroup 6 0x18c269814d003a012403085c9109e3502030c0fd1a260182031c0070ed600a42aa806900960c5c120802b06861ba4393850509560bac00185c9154e26fc5528a3f027e3552025c0070ed601a4013806300960c72031c2b70572001c013829700521554255876b0dee0bac001806901d61ab41a9863f0e4a013403184d3236208c404492b3022a090c09140638006018c872809f03ad018e25580672012008c11881150111018607a882a809b18ec2fc8721104900a6003876b00d200a418f831d004e012e120863e805301a40148317004e1dac98d85890c7e1a6c0e4402b800e0d04015831e805b33ac54f402b80561b140038341062e0d5c0d0800300d2090436584ab040e1dac52c863f0636481c28281a30a5a048c1f59013223a40248ef402b800e0d04034831700531a7c3dd85890e1e19ec0db87a6802b2aec4e08a9f148205845594007800e00540e391de803b172454f40078056005400382eb0006007418f8c8d01720ae4014401d800e00ac00a806903c602fc07f80d921ca48dc0d881cd0f5e1db401685550d8a135c0258315068a0444030801d1046018c78383f3009a3222031cbeb0de6431c60381b70782106c2ce4061868a1db429582e9065a0bfc38d8aea809719b418b402d8eda005401580bf21ca48dc0d881cd0f5e001c0168d19176e18fc12481f6805b005401580bf21ca48dc0d881cd0f5e000c00382eb0a120e8c9688abb153e220c559402b80560c7c15382b705720a5c2a6831d002a001c26f8ee1141a0b340018f1120be366c7488fc70b1a329401682f28093172403689be805700ac00a81048057000c02481c700961db400a800704c618fc871861d0056495c8ed83a5114226ac29c8abb1562290429284148057012c00180490eda29648718061002a0bac13181b100561bb2030c04900960182024c04b002a001c024404f93862b1c5509223157901260f1876d000618fc87180490c361874027819f23bd013e0d880ff009e42344d5806280974aac8ef8015800e01a4688801500960c7c18e82a7011e010c453889f249631cc2bc80d6811f03e400a808f0856012c18e831f054e001c17580031dc22834048c50501dd023e025800709be012c18e8357002a17ec00180690c021a8c1e080071a22098c90b863d0c760c7c153854d089e0bac7708a0d011e22840588090811f0ae419d848d06ee446c00c929709162aca025c015000e344407c80fd04c61db4025804300f203ec31f80492506016c08788a1011e14d4213410f82ea0654047842681f7001c1b9804b8eda00540038d1101f2098c02584250856414c047852b1141012e02586c50eda0054003844f01ea03f4034863b0c0203ec1a58349062a0d542ac866703560ccc2da839f002d03ee2f1804b0956005400380f501fa019c00184d701f606d419d814d062d03ee175834505720c5424680c9137e2abc54d8aa503b61b7c13981808193172496a8273049a2a4a025c76d002a001c68880f90096109421580610a56023e31f90e317d101863b6834b057635a2025c76d00d2098c90b85fb0c021fc415d8208802b005400391f0802b001c00a834b054e012c18e80c9011d012e00a834906aa0d2c15d8853000e113c68880f91d1e0bac00182630eda018425586c502220914450853b009627ac0e881228097012c29d863b06ee0a3a030c76d01f2001c0018060802b001c0478015063e0c7415380c99dc2137200ac0f501fa03ec0b6808f01f61b1435685550956001c22780f501f203f4747806705d6000c15c82a70192043c00a81bb03d205d4254845d2586404c6758aa0802b02cc0d2813b0a0a0052087c6c50eda371424c863f0cce02cc1c4814f0c1d03ee04786c50eda15542558007089e344407a80f901fa3a3c03382eb000601a41318023021e320c08f8357062a0d140b981b5022206a409d82d9048a0fbc24d90130bc603ec54f84cb150d03ee35e80fa823f001c3b6808f021e320c00182eb00ce12ac1318527071a1d6454a8b32821f017c6e283a7256e18fa047c00705d6023c18f831d054e3b8407c8a0d0006019c0118b6901df172405c408f800e344407c80030eda0186030863f21c6371494d848b00c7404c55840618eda001c1758263000618ec95b81191d161b3c94b869f1906122c2938a9f0ae62ac2014c0ef0039001e014831d063e0a9c0ee80068057414c255853b0a0200ac5518aa1248e2aa2003c029063e0a9c18e8ee10052001c030806904c6035c52c8063079d001e003808f0832018420e90e50bf6164c01482eb000601a418f831d210a02e415c86a3003a0f041a486f301621722047c0070b26183c2e98f2718e220a495b863d0c760184014831d06ae0314354808f0a2103ee4e889c50a26272a047c08f075102d600184c680c300a400382eb000601a4131806701fa03e407a807100e60c740dc83c7063e0d5c61782b9098e02d406b8a5900c20dfc05c80fb021e18742d6410f80ce0bac3db813b0376172435e86ed0a0a26cc829870881f705bc3ed80ef8a0a172205ccaad137e2abc4db8aa480c3131c17580230802414c0bb86ed01661f6c03085050ebe359a030c2eb027606ec03086ed0a0a1f6a05ac63b0c7a164c087880d0272103c40a4029800e00a408240918b9202444df8aa5024e28fa048c5c9154e26fc97b8aae811f) (ReplayFast.packedGroup 6 0x17cc03581d0836329cc25b89b0835317244d041a38ac218220d0d031017a3c7a0cbc235087904162dc81048323164438b83890c15058e35e8163172105f65138be102fa2e120c5c76102c1060619d852b223105f60b08bd482eb00348a04173804e19a20a1cb6f1772050c50a4171960e2c7c0a189da800f1db41ab869f03aa0c54003857082db070c639814e82c30c442914159800618da0aac03908ad053e03485788293158422e4147855a0ca42b0855f0526091a09fc00304c904e68f781fa81830fd4060409f807a01d4009809f02b21dfa09ad0ef20b904c6398853b0cb60f8c0a9412d825a11e486e412da06240dc2428e8082533f5c73784871ff504464428110824f0c344ec412188da1e3c817411f861e0c34510411b8cb241248624115a3de09da089c11b016504464fc82f513cd043e18682f513d104166758b7681f7092c50340c98a3a0322077cf5d0f1a458c22240d9a4560362076c11d06ed03667b885190a3629ba064c759225a4712061c305139e483c556404f809e26fa05fca45075a337a05cc28d0fe21c3406240b581320fb2058c32d054e09c2052c34b08e20d1200ec4ab185e0072047c34b068a31dc16c81b480db0c3417a89bc809f013c41e4051a436303a027c9d10a3a270a025c1e301ea01c4039859a803b007425984cd139100ae9838aa0803b270425b8ab4802313d42758c88800f0e242c8870d0c1d000e008801d000e098c0258003263a44740ff908f0402478c91b81b1001a15842ca912101ae10ac3db829104460ce429783428007012c0018011011200740038263009e44740ff8201246e165406b84470f6e00aa027c00300220224003808a8097001c00e800300224364044808a8053129c7a84011800e0074025931d0022001c00e804b0b4e1db407c8d11089e023c027869f0da200a4028863f21c61094036842a8053001c3b6869f0dae12ac368800300d2029431f90e3253600a2052c24125860e242c892b702a5023e3b6848f01ae0144098404f81f203f402585a70eda098c001804f00a2035c31f90e3084a10ac368806d8c360fcc391852b069501463b6806904c60b3c17686010bf60824311404f8096169c3b68069009e18fc8718dc5253601448098d2a80a3111c1858ab0809f0b3c17692c306960d1411181730de2179c21f83d88023001c00e804b00224c72025c76d0b660804228911e8023001c3bd876d003a01a407e80f521b201c42d38011091e0f1c39e80d70d321a7c2d482ed0322175463b4011803a436407c80070eda000c034804b00a2004434f86d7078a013c036842b0a0a45244df8307150d013e3b6869f0da245cc32787830a8a19ec052804e802301c486c85a700e603d407c80fd0ef6000c03482630022169c695808f014b3f0c110821b199a3b02047c2ed2586018c2108191002e179c63b801b242d0146003801d21b2022a008c0510c36187431d8451084a00448298063068a406400b40518eda18fc29485fb0c02044a025c77b0006142200ec01d000602240258003000e00742628a6c809701440258007263a0ab417082e3246e461406b406d8c7618f42fd860110d61a8c2d64051800e012c02892a3055a035c171405180e601c407a80fd00960074003806900a20f14036408981122ab418689ce81130c3c18989be80db0d5c26c90ad0d52053457581fb016605f417f4051886602d4178404b803a001c028804b00da447498e406d878e137a025c01d1112012c00393208097007402884df000601a4025835300a2007444480f501f203f4255806d25460244215406d80e201cc031888900ce12ac68d80b309b2057c24a80b90b92032428284e480c705bc1af404b803a222407c80070006098c0258061a546022a028c01d000e000c44490851fe9012e444844700572a0c5508ac51522030c4e1402980ce03e480984331542270c1868022803b000c03480070eda012431f80290bc600741ab81d50d3e0e2415485e72262192c95b865d058e12ac0df833b218e4b3c523870b22922aba00ec069000e1db4024863f0052007402580510d3a38f42d9867f058e19dc01585fb0af2029498e80f924d63444030834904fe431c7834061867606fc2d380c480a3001c034876d009218fc014801d09ae012a015c5a70055012e3b6800300d2012431f86d50dae16a434d869d0bf6174c1c08f270ff6122c54f8ab508922aca014c29b0d3610da00ec007003a12ac3bd876d000601a4024863f0bc600a402885fb0c020a34311862f0cba0b1c33b804b00c20d249678355218e0f0436d81c5155e2a944bd870a80c30cec05f81bf21ca0312028c069009e018c1a4835500561b44028931d223a44dc1e5800921b5014696180fd01f203d4038807325460144030406383c60cec031806d0b664c72036c6d10e9201b41e5911d0b26202c00682c123160b2a036c7490396436a031c1e3256e4b0c07c80f500e201cc80492a300a21244030867f0d823b241b3808919e208c2030c6d105961d240c8404b878a16b2024c61b0c3a15b4228402b8cfe03b2014c76d00d23c9c641839721c60f142e9862f0b2a4c7200ec77b0eda01a436a85832472453433b863f0d363b242bc8f271de6065c3fd4007805212ac01580070ed60bac001806904c615540258343062e0c7c374824103aa1c9c30d8505026a)))) (q (q (q (ReplayFast.packedGroup 6 0x1834916850507ea1234080811d026e172400f41379cae04dc1438217048104de5e68ef4803f007c0a88de2822f01c4039800304ce0964066816f01fa03d407c8117062e0514130873f011e04dc6a1411784b20334039807101fa03e400182b90682124408b860c82e701cc07e80f50006001c1338259019a05cc2ea825f03120504333871306620d220c4c68901660964066831d114e0a4c11d834882e7000c1338259019a487c039807101fa03d407c8189078e05cc18e831f054e0a640d0c259019a0d24031833903371cfc13041738006134c36281a102e6066c30641a1862e0d2c1a187130141066e18a817300c6228405986d300890626001826704b20334039807101fa03d407c8189063a0c7c08c83c90b26103c0ac832705510626001817b84ce147c1304141879206ac2c985ca82330f242c98ef2822f10641e440959caa3a5410b8e40806706ac0a04007812a0a4401986c9000e037e13291a104dd02561488033078a017c07a80fd00e6037c18b8095029a428c38180b3023a05e4125409581be0c5c03980f500660a441e2805f022e034c1598bf90db2012c0c4822f0129045e06f8317052201cc07e80f500be034c1598bf904c209dc11d834281bf0aec01940d38006099a019c00705220f14733826f05220f140e4851f00660c5c3d3805f01ea01cc63c80d3009602540c440d3878a0a440e4851f00660c5c3d3834a817307c416c804a81434734035c2d9065602ca019c3c50522001c733803304dd01564d3898f096e06a2019c291062a0f140e4851f0372001c2ce8e6700be0bac07c80f501fa01cc133826117f20ae4153805500c602cc019849d02be1a741cd823f081100ce1e2851f17f2017c039859d04c2015403182970066005c19d87db023a38242828019084a404c12940558f76162434d9147044500ce967805f078a01cc28f826117f207242ce8e67083e1ab41c583ab00ce018c1a480a1002e0154190823d020200641468033034e196c0a98397018201ac02284e10172378c1ba80d301be085c83e82511c61037e7bc82511bb9034e40288650ffe20843e99081089a19cc2f48fce8173107c78c80b90ffe21cc1ba92651dad02e641087d3089a420476e40a180361b4c00b889b013210948098209022d027e7b8881a807726945a78a1516de17dc09e882e8067142454989c7151a2b32003c1b9000e03e404f400785220f1402f83ab05d6001c00180f501fa01cc1338259019a00ec08c8317052e0ae415382bb0a3e09842ea80330c0a02e2019c0f501fa000c133851f04c21a24059813b07ea03ac2f181b900be019c5a6917d0af615840bd83a9245a1b4c39c90af01be040400c81a50336069c0d88763014236a40198509034102864d988070a1a093425b8bd280674b3c00c822b049200cc12a87cb0f92211c3fb822880670dd43ff836103ca00cc0698217041a1dc40508e1e84934b3c3fa88430453468c05188070a8d034e3df87dd04520b5c16985b10d2a034a0d8cb5313d22d5c29f8b3e834f28bc5f1419b949e06c452a824d136105ee11581c907ea096406686ad09121a7424e815f0d9e006403f809b04761d4c2118503069214140c1817b03362b5455281a7153905ee0bd82491dee3b5c7809271104e4992124c03301561e143c08e49143a04ba0cdc2570f921fdc83f8b830ac62d6208cc00304ce0964066869f062a09dc34780958006099c1a280a50476053414d82608077000c306803b0e8a088c34f85d3012a382419e8316800f0a441e2806904de01343b680070c0217ec12487f0800f017c137863b05221db4034804d04ca05d474383c503724b0c95b800702320c5c0e48dcd056a1d1c0cd843b07ce0984704879f067644e429d84fe858f08ec0c442bd8e2e1c340fe42b38c564b6a154c0b304b203341498062853f311421d429b92024b6a14cc027052719a416e80b30d120982148c31f063a0f141538ee110ba261a147c31d063e0a9c77042799c3a3c4c749904d1f320f3483141ad9c1a0982054c0a904ad066e7e092b7087648720cac19b032a02ca0b2ca5d173628240b281ac80b305e4281403d807a016213bc69f0591045e7b882528227045c089418ba1460f14575412197922dd450d818b178503be0778445090a048213acced13f909ce1958195068d02fe05f82a284e339dc77682991f7103b66758b04819f033c076423594162e8c25b823484db2a1c18689ba84d30c1c18089be84c70c1c18082ef13c509763b486d084971934853414b8d921b2c34f835702961b640c7837b21464a5c174855d25c61ba4345424589ee2fa40ea424389d21162120cdfd1d0907b681081ed209d06b65b78cd51779049e0d68127160908d65b38ba30cc2282a118d289252e189c346422f8e1e0722116c58903f202e2111c7450d1a436a104c4590031081e67d8316840b17742ec86d883230d5c34f8388807718343b481910d9d00ce01d803283fb0d5c3e641fb861a0bd44f641f7a43e03020f6c3fb1c3d07a67a98dd507f63d820eec69f027107665c78a3883af28f45c9406d80da2a3c17d89be806f26d451d8a02806700cc01b8db0839b2a9466a8ad08397270c56191451521072639e87330d9d0716398842a837f10943a0842a836f11a4837410f821e2cfc17d89fc836b01a40d5815281731da405c406b84a6) (ReplayFast.packedGroup 6 0x8e0078069003e1db4011804d01bd008e00f876d00460c5400781751d0e001c13280df2586487c62b811922720f1c15c803d007608e40f6821703d100ee09b803a8047003c011876901be180c1374023854e003c034802304de1db40258007001e09bc3b68e87079209943bf80df0d8a487c3108f07078218042fd86eb0369012e1e3837f1cce17ec3f84023801e05d47438069000e0bac28282b9003e1db401183c909561b14025852b01be11642f183c1026e1b6c02a85c91712077c8d9404b992e14d40258a590c7e167430e813080970f0470688a080470f1c20c8e66803f09bc007c007000603d407e807100e6007c007804f063e0c5c034809101b2012c133921f004602cc16c82610aea018c39f85d7068a0d0c296831a80c7126c03183eb0e7e3c72025c0f501fa01c4039800f009e0c7c18b806901221a7c00f80f900960f1c215806b0e2a14bc050834280d7007c07c804b078e10ac027831f000603d407e807100e6003c18b8069012201ac133819b18ed01ae16c82730165012e07a80fd00e201cc007804f063e0c5c03480910d3e01ac3dd804a8123026c13b404b81f203d407e807305ca01c41758347013a02e4025849105460514282840d0382090c00c406b80d6024204ec0f901ea03f403982e500e20d1c2488505013902460e4806386720a2405d404f801e01cc03880fd01ea018c18e804f029a062c03480b3023a02ea027c06309b2007c00780630006099c42e807300e203d4082800304ce096406682b9054e03f407a80f905d6013c19d84911c122cbc04840a997ae28a43308b86806f058c01b40638572003c00f807300e203f407a80f90006001c1338259243e033403184d30d3a1cac68c91cb0376026c2ba81170152050424841178d3a009c3b482d1018902a60e486ec80c7000c1338259019a487c18a82b900e601c407e80f501f2045c054833b009612442958e090da6018a08bc259019a17cc011857501661b4c1f740a98006099c18a807300e203f407a80f901520f1c36686c50856045c013871c822f09640668177069209fc00b825f203102a6001826700e601c407e80f50152041619e8027182102a612c80cd243e0c540bb83490166005c369811d022e493c97280638aea0fca011c1790169003e00f807301ea03e40018007001e0c7c18b806904ce018c054802301b3134c61740238d3e03e417580670f760f1c67e865f202600cc011825f19f102a634f84ab0f75018e0528345058e0c9a007c00f063a0a9c00f80f9000e0bac03180a901b20f1c8098ee101f2000c033812100460414091cf151c3e094483240d990c6100401540a981f210941e3898680c712ac437404f84b203340d0834900c608ec45380b28043008402784af097a27f2027ca0509622e1a010cb8d13fe13245c0400f857203d40038439003e01cc03880fd01f2000c175802104ce0d0412c80cd0922141400784d3130e000c41e80a911ca185409180d9091a27f402789f9012a17ac23f90688247185406c8a07137e280441d910f244103660ed84c314fa2a942f48b8881532dec26189fa801f01cc01082b900e203e407e800304ce0964066804b06820c5407a801f05d61b4c916811d001e097c706866701fa01cc03880f902a21242007c259019a1244054800f20260f1c0e48324801f141467c800f024502a62ba850504b203340338425078e0dfc3f8875319f214242e48a8f220626fa010c0730006001c01081ef04ce02a4269869d239608ec3dd834881530084001826704be08ac18a82b901ea001c21c801f00e601c407e80f905d6057c0b380b3002e1b4c08e8e0d0a06199c0a1840101520c6c05180d9107902a6282853b067a4b3c41e817b1716442442087c7015212dc96989ae8287019c0b9814303a217dc7948f6b042e41d20b9c50502e5059e133825f045607bc1758167065e1e7c0bc80630dca199c18d850502e610040bdd2cf107a2e2c3b1910910821f1c05484b7140227bc4fd86e109cd02a652b8aa70bd602a20b9c987107a2dc20afc425084e0f1c0a8c505130e027641e80a2804303d403980f902a206ec04e802100d2057a010c15103760c5415c80f5003e03f407c82eb002e008408e817b030213f40b99013078e072418d86ec82e7019c0b981428303000c29d802718a105ee2128427078e0dfc28f81c90bc2140c3f887690a690546003815109a634620b7c0ef0285054600180f901ea01c4039801f01fa02cc0b782b905d605ec0a8806700d205e4012811d028614cc0b9c173078e03ba0bdc00301f203d400f80fd113605ec0a8c151202505ee00180f901ea007c0b782b901fa0bac033817b078e050c29982ab01dd05ee00180f502f505ce0e885f720b105be2128151878e05ea0a0c4e907d6045e20683c8803f01cc03880fd01ea03e4001800702e6099c12c80cd0096007c2ea825f022e0c7c18b81410cce0a4c1988344822f000c133825f04b2033415c8341092218348be841903020f2433387bc803f05cc001826704b20334025807300e203f407a80f9003e0c7418f832705720d0473e8490803f05cc03880730006099c12c80cd02de012c07e80f501f2007c18b82e5064e12446a18e7c803f001c0b9800304ce0964066804b022e134c1e384ab030601cc03880fd01ea03e41d582eb052e0ae41a083150922)) (q (ReplayFast.packedGroup 6 0x75434e8018803b09a4136401985ee12ec2bb40079d1e001c00ac3590023034c132400f8d3e00ca003c00700f603f42278d111686003c0218387004a157c02d8011063a01ec001826701ea2d0c44f879f238d0046003807b01fa34445a1844f001e010c012805b070e165c2af800304ce03d4008851f0f3e0982008c00700f603f46888b43089e003c021802500b601741c38561070606e407c86c5002a12a4008845c802b001c26b400f801e153400a401789ea117200ac00f063e0c74003807b0006099c07e80f501f2113c68882eb002a009c26f8c8d002e0ae400c86a9029a30bc25280b3003a10ec27a845d0ade1c748c6401980ce00640138231067a304200cc48b226a08d200bc00700f60c7c013831d0006099c07e80f505250056007831f063a001c03d800301fa03d417580171eda00dc00f8015029a1294059876f019d005602f8079007e00dc7b6829700f6000c13380f501f2113c6888067141a4a5c1188569169a098489c81351c1a382400c82bf06761d4c054817d002a00ac2db8e2710a241e2015cba316ce05845054015802a16f402a401f800e003c26f401d806e3db403d800304ce03d46888cb10ace02dc59c4017800e003c18f831d05d6019c26f8c8d185e122c11a82b92269003e003807b0006099c07a80f9089e34445a18067001e1b2400b831723ce007401b86d9031e007c2ae856700561a2a00fc05f074e32c40a6814b0875007636586c9003a1b0c175921f185e122c95d82351d4a007c33a867b006707e4019401fa08210c412d834a803b16440c8822d0841005e15d800f800e113c00791e7062e01ec001826701ea03e468882eb00ce005c00f801d006e1e9c372802b8dd22ce200ed21f007a011494d901304be33e400e802a808b1a7c3d3871d0dc61b9c16a845d15d605ba01ec7690aa60914212401f802e001c227800f23ce0c5c03d800304ce03f407a80f91a220bac033801f006e09841a580a51c1a053416c8bf10cce08c41218505003208d4525803c803f479c1758067243e007c0fb8045014a053416c804e808b10ac21281bf25ca2bac29584d70095007e0cd808e802f003c18b869f000e01ec07e80f5002e007c3348037920218ca00fc69f0f76135c0a68aeb0166046c1744017800e113c00791e7062e01ec07e80f501f2000c1758067169a18341a580a5091a053416c8bf10556135c94b850500320132007c00700f6000c13380f51a22003c0138769002e444c0d680c4802f003c19e83410ed2001c03d802700ae000c13380f501f23444175806704c207dc7068e090cce0314212848b0d3a222c0b2400f80ae0a9c18a800700f6000c13380fd01ea113c6888b4300c60d240079113003e10ec04a8e0d065e08f400b80b30b3a3d6424e8408803f003c1c5805700c60d2419082b9054e0a5c003807b0006099c07e80f501f2344417592890c6601142448e0d065e030433380b30276127400c809d013e10ac282801f006e048c1db90252036112c7df400f80ae018c1a482b9062a001c03d800304ce03f407a80f9089e34445a1921f008a3834197825f0cce005c0078064808b09644508575008a14d41f581d104f1018e18a800700f6000c13380f505d60cec0358d5b1a2232c482a806280d7001c03d800304ce03e468882eb243e018c706825f1c12199c2128065891610c4717406380f603d407c80031a22019c2ba825b07de404c67c80a080af001c03d800304ce03d46888057004e0cf43cd826080af178c15c82a7062a0a5c003807b0006099c07e80f501f2113c68882eb169a183403192cf06920c84035848900ae108c2e980950f3e383412f80b30cce04ec048921f215e0e2c24e80ef00ca00dc05884cd136502c67e490630896415a01bd2cf00ce0efc01b409180ce32c4245885517620244096847508f636aa04ac2611142290a02bc2eb000e0a9c15c8063069201ec001860d07ea2d342f1826701f2141420985350876126c3798cb104be199c245801f00ae378c23e809480c701ec001860d00c6099c07a80f9089e3444033833b091a1e6c22e82611202147c78384ab0a0a065409d80b1026e35cc2e48274816304dc00f40a183962ac2032cba500ca2ea48a98b66813b01440e640918542007a035c017252e05fc90f804480c715bc0d14055a06620cc790404f949605c2026c235017e00f2025c42b0a0a0bac03381c50a6a428c00c84ef07be08d40599289007a0b6405f403d8382008e26689dc803f20f45b3400f8d3a1cac8e580430389001e00780070046000c132801f0a99008e00780230a9900ee2c885d522fa056415e402384ce003c00386cb0792165c36486c304b20334011820504be16b42e04023801e1b2c00383c90b2e09bc12c80cd01ea15d4130873f0c5207e43da828b0e0215b41a2401f8d961b0c1e480430b2e01d400f86770c9e081a00fc17501ca01a40fc86d904c217740da400f801e008c18f803b003e1db406f403b8046003c00f831f062e1a7c1e0863b0eda05d474380b11c1a4454132402380460a3c011800f1b9a09ba011c01f007a035c011831d001e3a1c034803b0086227201ec00f000e008c00f82650c7605d4743803d0076010c2c980e504c21754123833d0c1d00f631e863b063a3a1c03486010bf604fc35181fd1c1a09842d6816c8077008c00384d90791) (ReplayFast.packedGroup 6 0x7400780110112000c0ec85e900e60bac44480db050601a405080630c2a302200ec003001e076400880890bd20bac444843301b60a0c0348073140a2e3400e80a100c618542dd401d801e0bac4448433171a281404480f7096e01aa005c011001608ec14087450e7e473200dc00f01b6000c013801b03de011200dc00f01b62224175801b0ade1584024401b801e036c0138003008a004400780db004e01cc1758889050601c4012809b0d1a4a9407c80fd01ea00cc00d801d00961a0416583410265007607e807305d6003c44480db050601c401292a5009a0b7c07c809b004e1a3421980652272016442e8023018a0ac400e4023801e036c013807305d622241418071004a026c34680f9000600dc011803b00ad016600784d8806f008c04e8056804706e42d6802301950076175888901b60a0c219913900ca026c26c801d0372024c074802386fe164c20080f6803b015c38c808e80374a8c88e8056801f0bac07e80f500e2000c03480150022006c3b4800f0416008c21b80270d32039c022811301220a5200dc0690022007412f801500e601c407c80fd01ea000c0648059003615742b480bb169a03c40d58739078a06e405680c10a1228bc2fb84250136009405c810d006e043c2f48ad280b301cc03880f501fa01a4008801d04be032400a82eb2502447410186d50ac2134c39c805901ca0ab48b9405985d6009405c810d00de043a00dc07300e203d407e80690022007412f80c904560054175801b004a043408e81130596197433f8e0d016e1bec03683490766063405680a3061a038a00dc07300e203d407e80f900d2004400e825f019200541758003003600cc04d856d0daa179c1e384d301ca45cc22d828500b203a477e85e30c1a02a428282af026e03bc86989fc81930044034802304ee002c1a2401d80d2004400a82eb01f203d400180450aea18a4228815b0ada1084064801c81df0c345c18e99171103a60a981f90065003e34f825d21fa19d433d83c5001d039e00a80fd01ea01c40398003004e19f408b804501ca009408682cb067a0032071c0e7095a43c44f880e31449039e5198a2d01c627ca02bc42500ad0396369804c81c71b7c3ac850b0e0e3792005c01b001608ec13540e1a23a00aa06ec07b005503666468a6c819f033c0594077808201da00cc15b003103564308dee81a70a7465740cf892a1ce2064c8350192086c11080d4807f4c1c528402f807e00bc3be40b589de02d2066c0ff01ba0042064cd49109205ac6a440c3800e477a049c735012502fe10d8f1481770e5c0cb40b9862a0772019c0e1006502de0f785de81630a7410840a18c5602560508399012901be1b2806f0436395a054c4231c12026c829924f1a2a00941cc921e814f3b9c05e8fd680a30a7c02840a58d6a267435b86b920cd025604a843c80db05e403640a1804a025429e409d8e22023a04ac0e301cd024e39b85ac811f024c23080950902023a04ac461036e40da049d06b08ee40f42319070811f11ac8134063823e2dfc189806280ab01542f8406f96a240ac74f846f1d090036006801b25e6080a036c3030a05013e30180de809b024c2204049850a012a015c02b263a46ac027931d0eda405a015c02b009e45cc3b6869f085d00ae00a804f0eda4c8402686d10d361a640018069009201bc0a7806d00220444047802b014e0254186809c811f031c960833b033a0b0416586ef011d027617d899a812b263417a898a80df013c03480491d51015e06080f6809f013c26f801880ab42c41bc404fa63a4c8402a83cb0b2a18ec89b80111112002c027805704c101560378095000601541e5406f813a01bc2234095813a01bc22380d7012a404a04fc6e90685027600183cb013a4c8402ac0df0022222439b8054813b035c037932101ee109404ace090652190a048c543066901be001801900de1cdc00883cb263a433c0ff82c3008e1bbc156855d037a0982047c04704d501be00180de80d717b436f80c880cb1f8c4fe8313170d018e08f89fa806f07ec07d4033847e098200cc03300321b54162803680a318ac0284033806600dc88e83d1257e03cc7fa40578c7a18ec03485d5111238340fe4055809e098201bc033006e361a028c0e904c1013e21981c321e61a9c173402b8056349411282191bb500ce0198019009b0b1498e40338daa3234019931c80971a8c1714045802209bc06e8260807f00bc037403d8b02161c806402b9bf6171c69740198056036c00c83d1223a4c92019d11d07a100ae36a91e52639008e131802313ae0bd44ea4023861a0bec57d401f8f820b5a00cc019003e13140618ff4803f0064015801f191a008a00fc01f00323fd42ad81f50065007e00c801f164a284418489d8803f25b400cc02b23ca006400f80511b0d007e00c802b23ca361c01e803f03ea007a01fc02b23ca0064773403d80323fd400c8d83077a3fda00cc02b23ca006401b4023a3ca00da00cc1270056008c2c19131007a09bc3b68019247100f61778307060209bc22189e28047479401b8023024d00de41b821f04423692011c037097e008a01bc2ef060e0c042c1913113c61e9c2598301060e0bbc4f1801113fe03740a680a480571b54015896c806700cc1de83b91dda44747ef40339a96362488e83b71af900ae36a80da803f27642618b148033))) (q (q (ReplayFast.packedGroup 6 0x8dc00280f7084a004c10d8f3880274364020809b00262222002ccbb1ff60ab41618fb1000a39ba001d11d00060372006c05b00624474022801904b2000c02f90651f86003400a8ff701e6003c03b80e0802b0adc411838f04020c6474a9067059a42a43ff90970fa608dc2328f9b028e3f2a006c05b20ca4474022805923421d4c00c83ab00761ffc3b9800d042a12ac7b283ab00b6035c001802b1fee4ca402083c5002a41141738391054a0be2006c045075600ec402886507a2416c0068e8f21b2419c052829708f649941568fca80bf07cc0038e1f1bea086c6ea405b804a016c95180e080b70094014401b8086006a02cc5870b02419202bd3271031007e00f845c809301246994055808a014688e80318062477a027c019063d013699493211ac6086c6ce40459bc601147eb8f5304364082022ce8f0089012e74a821d1ca9012601282eb00923a3c88e82b7104636445fd8d9f23ca08046a08587049e36846b781471aee001614e8004809300940038d5104a2367a023c149212501168108f53043a3642012d2ab0185003e1d5800f00f626aa007c9ab000e00a44d580f90096009421584250756000c003804701fa003c04c84ef25ca2fa40224025809626ac1d58007008e03e4012830b01fa01340278041001e012408889eb016a404a027c031135501364d583ab1a21012e01b89aa808f3c7401489ab004a056c22840258756137c2454013802604e2010c1ff004a066415b802101c100960238003011a01f401288130e66461406f40258006031c3b5804e802b06cc00a402181f2009200dc0210035012634f81148037006c03c40138012004c08a403d89561b54646401f89d6007a01dc0350b0e3002019c0331ea500e604f8726806f4a8c01840339baa101c7b34031800e00a604580238046084c1108f64804702fc75c40158376008a007c015001d009e00a871c804b00540c94023802a105a010c01500b5007e00a80ce80331db48d04005890e00e41b086450206101c00c889701a2001437e86f90ffe20140e781850fa6219423280d324ca04f48e186930fd21fb43f387dd035e224416b80810b8602c200ec04100be3ab400dc00100e900662c2867122e2225a007c05b1cb100361c780188017055c0154005807204bc891837c8003001c00d800100164474045400181f2002c6fa80f90016111c00783ab0002001441a887f21b2056c5988361007a00d414b901106f21ffc40287d310ca00347c68fbb1ea239e404280d3046602c2006c361049e3e2c7998f7b1cba079c2d28645090e00744264005800203e40058447001e0eac11580051fae00f401a83790ffe20143e98865001a09442f48ee721b2056c59882971f6204a499d8ffa801b00f48068fbb1ea2085c777825521b2056c59887c5052e403c73c87e50c8a034c0aa8487238619c2002c22b0016000400a80f9088e003c07e80f500e201cc00183ab001a00f401a837910021dd4002900d1f763d4401485a5042e056c59885bf04aa403c73c875f246a1f2c4368155030e4322002c00b00020944002829721b23b9a002c00104a200140ad800b1dcd00160008251000601cc03880f501fa03e4005800f002a00341d5803d088e00d41bc87ff0fa607bc0028425013638240128321020204747d8827d2102191c80040058756003c00580671f62000c4b48a1b01d63fec01a837910121e243ff87d306c219142ab800504fa09ec00f83211e9e382410681691fdd00160028103020e042405581cf0f3a057200fc6450fa609ec09e8021041e168400f822680431f4c322827d064238241b0884d0b8a3faa006c4471fc23ebc7ef8f4501aa15f42d28ee521b2056c59882971fc639b40188103004210947ea80870019008673681031fc619140f7809b1c120094190811d21023f641b287d3021621cc00ec5e50ce1003614b896b001a17142f28fd50d0a2f2a006c64503d60c8c3d987d70f51000607c800b088e003c038807301d60eac010801d000201fc04380830102008c01e837910121e240578027001600cc007807303de01c4012920d01fa03d4033800d006e38247f5403789aa0cf4059803b009204ec0d787f906b626fc54381250f550036039807101ea03f4005800f03de0094906800d0306002c07c844707560d2c14b80a6801b00cc08e810d03de003486c815b09aa0cf41b280b3027600ec02480370eca1d5c5574049839e074c4df403b86a20d345474037835e1fe41ae8aa4804f03f407a80f9004207bc00e807f004a021c019810d088e03ac000803d06f220243c480af241a02040418003004e00344e690d9152e0cf40e7813d06a22b7c0d787f9190e2aaa013cee701d600f41bc88090f1202bc401885f10021dd405e84d10a9e01542a8802680674a9c65b4027800609c42df90bf1d41008e0058fd6803b111c075801c8043111c0758021003b00747eb4021810a3e1a00ec03d23f9006e0058060801f025c045800b801e01a406d888905d601c40398283004a002c00d801d061a0c4c5ad401d93ea0c3c4f7401b80e60bac007888901b60a0c0388069004a006c219800303b20d3c00e875d0b720c4c187916113fe1b7c348802300ca008433186ba80470c3c18986130c2a185c03189d3087602541f48050803b006c00781d7001e1b7c044801d004603dc0f091b48047) (ReplayFast.packedGroup 3 0x2e10a8004800f00048ef4005809a00060038005001a03f407a8001089e002c01490d902ae39642b0914d00ba007c214400d801a00440ad80288023003c07c8001007a00dc21589eb00ad00360058001089e06e407e801b001a06ec02180f918f649cc1c391f10daa15842138017085100360dd804324e61b5421484eb008d002e005800101b1002e028800101e6003c00e8022800b0074014400380620084008805b0062000c15b804e8007016c018911d0006111c006821b0065000e02d800d00063fe410d8f66800700c402d911d005643640058599008a016402f8035001a000c1d583790ffe425c00c80d704b2)) (q (ReplayFast.packedGroup 1 0x67c15b8823071e423c10080090aba002c066831703c61a7c0e3876900721eec01384ab12021eb41d2800f005a03b401f8049009604940958053005d) (ReplayFast.packedGroup 0 0x1826f000203ac00282eb004a01541b88059000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29067 : (runProg 6 (evenMask 217) (s29067,get4 s29067 0) p29067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h83 h84 h86 h88 h94 h96 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7677,(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5007 u76 76) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1934,(R Z6018 u116 116),Z1934,Z1934⟩,⟨Z2791,Z6993,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1262,(R (R Z5316 u86 86) u96 96),Z1262,Z1262⟩,⟨Z2153,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2153,Z2153⟩,⟨Z3009,Z7132,Z3009,Z3009⟩⟩,⟨⟨Z406,(R Z4292 u86 86),Z406,Z406⟩,⟨(R u20 Z1405 20),Z5519,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2345,(R (R Z6633 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3194,Z7256,Z3194,Z3194⟩⟩,⟨⟨Z669,Z4674,Z669,Z669⟩,⟨(R Z1759 u106 106),(R (R Z5732 u96 96) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2544 49),Z6821,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7421,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z985 20),(R Z5034 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1971 u104 104),(R Z6090 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z7020 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z255,(R Z3986 u86 86),Z255,Z255⟩,⟨Z1303,(R (R Z5364 u86 86) u96 96),Z1303,Z1303⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨(R u127 Z3056 127),Z7161,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨(R u48 Z2364 48),Z6700,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3221 94),(R Z7284 u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4852 u96 96) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1812,(R Z5761 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2596 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z7479,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7767 u116 116),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R Z5078 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨Z2912,(R (R Z7046 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),(R Z4086 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1330,(R Z5385 u86 86),Z1330,Z1330⟩,⟨(R u48 Z2254 48),Z6470,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,(R Z7186 u83 83),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z525 15),(R Z4516 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1545 94),(R Z5603 u96 96),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6741 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7305 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4942 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1846,(R Z5801 u106 106),Z1846,Z1846⟩,⟨Z2700,Z6905,Z2700,Z2700⟩,⟨Z3512,Z7591,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7828 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z1181 u83 83),Z5152,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2137,Z6212,Z2137,Z2137⟩,⟨Z2976,Z7080,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),(R Z4162 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u83 83),(R Z5424 u106 106),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2295,Z6564,Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z7224 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,(R Z4552 u96 96),Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6769 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4977 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1901,(R Z5850 u106 106),Z1901,Z1901⟩,⟨Z2750,Z6938,Z2750,Z2750⟩,⟨Z3578,Z7650,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7682 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R Z5012 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1944,Z6034,Z1944,Z1944⟩,⟨(R Z2801 u86 86),Z6999,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5333 u86 86) u106 106),Z1273,Z1273⟩,⟨Z2189,(R Z6292 u83 83),Z2189,Z2189⟩,⟨(R Z3015 u106 106),Z7136,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4310 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u20 Z1409 20),(R (R Z5535 u96 96) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u48 Z2350 48),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3201 u30 30),Z7264,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,Z4706,Z689,Z689⟩,⟨(R Z1763 u106 106),(R (R Z5737 u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2548 49),(R Z6826 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,Z7429,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z7755,(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5040 u76 76) u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨(R u127 Z2850 127),Z7029,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z267,(R Z4022 u106 106),Z267,Z267⟩,⟨Z1316,(R (R Z5368 u86 86) u96 96),Z1316,Z1316⟩,⟨Z2241,(R (R Z6424 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z7167 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z475,(R Z4442 u106 106),Z475,Z475⟩,⟨(R u94 Z1478 94),Z5561,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2382,Z6714,Z2382,Z2382⟩,⟨(R u63 Z3232 63),Z7289,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4884 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5773 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z6881 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7486 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7781 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1075,Z5102,Z1075,Z1075⟩,⟨Z2104,Z6182,Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z7050 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4098 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1334,(R (R Z5390 u86 86) u106 106),Z1334,Z1334⟩,⟨Z2258,Z6476,Z2258,Z2258⟩,⟨Z3110,Z7192,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),(R Z4522 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5608,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6751,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3259 127),(R (R (R Z7336 u40 40) u83 83) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4946 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5814,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2712 49),Z6912,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3531,(R (R Z7614 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3827,(R (R Z7832 u40 40) u104 104),(R u20 Z158 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5160,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2141,Z6220,Z2141,Z2141⟩,⟨Z2984,Z7102,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),(R Z4258 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1393 u83 83),(R Z5443 u96 96),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z7233,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4609,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5714 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6778 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7387 u83 83),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4984 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,Z5886,Z1912,Z1912⟩,⟨Z2768,Z6959,Z2768,Z2768⟩,⟨Z3593,(R Z7657 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R (R Z7734 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z937,(R Z5019 u76 76),Z937,Z937⟩,⟨Z1957,Z6050,Z1957,Z1957⟩,⟨(R Z2805 u86 86),(R (R Z7009 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R Z5343 u86 86),Z1285,Z1285⟩,⟨(R Z2214 u47 47),Z6328,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3024 63),(R (R Z7153 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4328 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z5542,Z1413,Z1413⟩,⟨Z2355,Z6656,Z2355,Z2355⟩,⟨Z3211,(R (R Z7273 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z703 94),(R Z4749 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1788,(R Z5751 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2572 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R (R Z7446 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7759,(R u1 Z40 1)⟩,⟨Z1031,(R Z5045 u76 76),Z1031,Z1031⟩,⟨(R (R Z2002 u40 40) u47 47),Z6132,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2870,(R Z7035 u116 116),Z2870,Z2870⟩⟩,⟨⟨Z272,(R (R Z4060 u76 76) u86 86),Z272,Z272⟩,⟨(R u94 Z1321 94),(R Z5373 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2246,Z6448,Z2246,Z2246⟩,⟨Z3082,(R Z7175 u83 83),Z3082,Z3082⟩⟩,⟨⟨(R Z506 u76 76),(R Z4470 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1482 94),Z5584,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6722,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7294 u83 83),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4914 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z5786,Z1822,Z1822⟩,⟨(R u20 Z2654 20),Z6891,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3465,(R (R Z7571 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R (R Z7801 u40 40) u104 104),Z88⟩,⟨Z1095,(R Z5138 u96 96),Z1095,Z1095⟩,⟨Z2122,Z6194,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z7056 u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4116 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,(R (R Z5400 u86 86) u106 106),Z1356,Z1356⟩,⟨Z2262,Z6488,Z2262,Z2262⟩,⟨(R Z3119 u116 116),(R Z7199 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z568,(R Z4530 u96 96),Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5623,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z7341 u83 83),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4951 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5822 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6917 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7626,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,Z3832,Z7839,Z174⟩,⟨Z1235,(R Z5165 u106 106),Z1235,Z1235⟩,⟨Z2145,Z6230,Z2145,Z2145⟩,⟨Z2990,Z7112,Z2990,Z2990⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4272 u86 86) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1397,(R (R Z5457 u96 96) u106 106),Z1397,Z1397⟩,⟨Z2331,(R (R Z6602 u40 40) u104 104),Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z7237,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4626,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z5719 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R Z6790 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z7392 u83 83) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4995 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R Z5968 u83 83),Z1922,Z1922⟩,⟨Z2776,Z6973,Z2776,Z2776⟩,⟨Z3614,Z7665,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7746,(R u65 Z27 65)⟩,⟨(R u20 Z978 20),(R Z5024 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1967,(R (R Z6076 u40 40) u104 104),Z1967,Z1967⟩,⟨(R u63 Z2826 63),(R (R Z7016 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z5351 u86 86),Z1296,Z1296⟩,⟨Z2224,Z6344,Z2224,Z2224⟩,⟨(R u127 Z3045 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5549,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u48 Z2360 48),Z6676,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3217,(R (R Z7277 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u94 Z711 94),Z4824,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1798,Z5755,Z1798,Z1798⟩,⟨(R u113 Z2576 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,(R (R Z7470 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7763 u116 116),(R u1 Z44 1)⟩,⟨Z1048,(R Z5054 u76 76),Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z6152,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7040,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z282,(R Z4074 u76 76),Z282,Z282⟩,⟨(R u94 Z1326 94),(R Z5380 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2250,Z6464,Z2250,Z2250⟩,⟨Z3091,(R (R (R Z7181 u40 40) u83 83) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4490,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1499,(R Z5598 u96 96),Z1499,Z1499⟩,⟨(R Z2399 u106 106),Z6731,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3251 127),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4937 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1833,(R Z5796 u106 106),Z1833,Z1833⟩,⟨(R u20 Z2665 20),Z6899,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3493,(R Z7575 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R (R Z7823 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1129,(R Z5143 u96 96),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6204,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),(R Z7064 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4138,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z5406 u86 86),Z1370,Z1370⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6548,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3123 u116 116),Z7218,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z580,(R Z4542 u96 96),Z580,Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5656 u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6762,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7358 u83 83),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4969 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1893,(R Z5842 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R Z6928 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3569,Z7646,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3854,(R Z7846 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1257,(R Z5176 u106 106),Z1257,Z1257⟩,⟨Z2149,(R Z6256 u83 83),Z2149,Z2149⟩,⟨Z2998,Z7116,Z2998,Z2998⟩⟩,⟨⟨(R u88 Z391 88),(R Z4280 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R Z5489 u106 106),Z1401,Z1401⟩,⟨Z2341,Z6616,Z2341,Z2341⟩,⟨Z3182,Z7252,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),(R Z4654 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1735,(R Z5724 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2540 113),Z6812,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7397 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5003 u76 76) u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1930,Z5990,Z1930,Z1930⟩,⟨Z2781,Z6977,Z2781,Z2781⟩,⟨Z3618,(R (R Z7671 u40 40) u104 104),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7679 u116 116),(R u1 Z5 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5009 u76 76) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1941,Z6024,Z1941,Z1941⟩,⟨Z2793,(R (R Z6994 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1264,(R Z5318 u86 86),Z1264,Z1264⟩,⟨Z2154,(R Z6272 u83 83),Z2154,Z2154⟩,⟨(R Z3012 u106 106),Z7133,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4294 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,Z5530,Z1406,Z1406⟩,⟨Z2347,(R (R Z6636 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3198,(R (R Z7258 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4686,Z671,Z671⟩,⟨(R Z1760 u106 106),(R (R Z5733 u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2545 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,Z7424,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R (R Z7752 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R (R Z5036 u76 76) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1972 u104 104),Z6094,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7021 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z261,(R Z4006 u96 96),Z261,Z261⟩,⟨Z1308,(R (R Z5365 u86 86) u96 96),Z1308,Z1308⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨(R u127 Z3057 127),Z7162,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4426 u96 96),Z459,Z459⟩,⟨Z1464,Z5557,Z1464,Z1464⟩,⟨Z2367,(R Z6706 u116 116),Z2367,Z2367⟩,⟨(R u94 Z3222 94),Z7285,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4857 u96 96),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1813,(R Z5768 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R Z7480 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7777 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R Z5079 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,(R Z6172 u83 83),Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z7047,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z295,(R Z4088 u76 76),Z295,Z295⟩,⟨(R u94 Z1331 94),(R Z5387 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u48 Z2255 48),Z6472,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,(R Z7187 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),(R Z4517 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5605 u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6742,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),(R Z7306 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4943 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1848,Z5804,Z1848,Z1848⟩,⟨(R u49 Z2701 49),Z6907,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,Z7596,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R (R Z7829 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),Z5155,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2138,Z6214,Z2138,Z2138⟩,⟨Z2977,Z7097,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4170,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u83 83),Z5429,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2300,Z6566,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7225,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,Z4584,Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R (R (R Z6772 u40 40) u83 83) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4980 u76 76) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1905,(R Z5851 u106 106),Z1905,Z1905⟩,⟨Z2753,(R (R Z6939 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3579,Z7651,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7684,(R u65 Z20 65)⟩,⟨(R u20 Z924 20),(R (R Z5014 u76 76) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1948 u40 40),Z6036,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2802 u86 86),(R (R Z7002 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R Z5335 u86 86),Z1274,Z1274⟩,⟨Z2191,Z6304,Z2191,Z2191⟩,⟨(R Z3016 u106 106),(R (R Z7138 u40 40) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4314,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,(R Z5536 u96 96),Z1410,Z1410⟩,⟨(R u48 Z2351 48),(R (R Z6648 u40 40) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3203 u30 30),(R (R Z7265 u40 40) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z693,(R Z4738 u76 76),Z693,Z693⟩,⟨Z1765,(R Z5740 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6827,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7431 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7756 u116 116),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5041 u76 76) u106 106),Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z6104,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7031 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z4046,Z269,Z269⟩,⟨Z1318,(R (R Z5370 u86 86) u96 96),Z1318,Z1318⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨Z3068,Z7169,Z3068,Z3068⟩⟩,⟨⟨Z478,Z4446,Z478,Z478⟩,⟨(R u94 Z1479 94),(R Z5566 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2383,(R Z6715 u83 83),Z2383,Z2383⟩,⟨(R u63 Z3233 63),(R Z7290 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4887 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨(R u113 Z2634 113),(R Z6882 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7487 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R Z7798 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1082,(R Z5104 u96 96),Z1082,Z1082⟩,⟨Z2107,Z6184,Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z7051,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4100 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1338,(R Z5396 u86 86),Z1338,Z1338⟩,⟨(R u48 Z2259 48),Z6478,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3113,(R (R Z7195 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z556 79),(R Z4524 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5610 u106 106),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6752,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3260 127),(R Z7338 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4947 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5815,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2717 49),(R Z6914 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3533,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3829,Z7833,(R u20 Z160 20)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5162,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2142,(R Z6222 u116 116),Z2142,Z2142⟩,⟨Z2986,(R Z7104 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z353,(R Z4262 u86 86),Z353,Z353⟩,⟨Z1394,(R Z5447 u106 106),Z1394,Z1394⟩,⟨Z2328,Z6584,Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z7234,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4611,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6781,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7388 u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,Z5918,Z1918,Z1918⟩,⟨Z2769,(R (R Z6964 u40 40) u104 104),Z2769,Z2769⟩,⟨Z3594,(R (R Z7660 u40 40) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R (R Z7741 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z972 20),(R Z5020 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1958,Z6054,Z1958,Z1958⟩,⟨Z2806,Z7011,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z5345 u86 86) u106 106),Z1286,Z1286⟩,⟨Z2217,Z6332,Z2217,Z2217⟩,⟨(R u63 Z3025 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4342 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1414 20),Z5543,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2356,Z6660,Z2356,Z2356⟩,⟨(R u94 Z3212 94),(R (R Z7274 u40 40) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4792 u86 86) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1789,(R Z5752 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2573 113),Z6842,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z7450 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R Z7760 u116 116),(R u1 Z41 1)⟩,⟨Z1032,(R Z5046 u76 76),Z1032,Z1032⟩,⟨Z2015,(R (R Z6142 u40 40) u104 104),Z2015,Z2015⟩,⟨(R Z2880 u40 40),Z7036,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z273,(R Z4062 u76 76),Z273,Z273⟩,⟨Z1322,(R (R Z5375 u86 86) u106 106),Z1322,Z1322⟩,⟨(R u48 Z2247 48),Z6456,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3085,(R Z7176 u83 83),Z3085,Z3085⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4472 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1483 94),Z5586,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6724 u40 40) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z7295 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4916 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,Z5787,Z1826,Z1826⟩,⟨(R u20 Z2656 20),(R (R Z6894 u40 40) u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3467,Z7572,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7808,(R u1 Z91 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5139 u96 96),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2125,Z6196,Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R Z7058 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4118 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1362,(R (R Z5401 u86 86) u106 106),Z1362,Z1362⟩,⟨Z2276,Z6492,Z2276,Z2276⟩,⟨Z3120,Z7201,Z3120,Z3120⟩⟩,⟨⟨Z574,(R Z4532 u96 96),Z574,Z574⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5632 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6759,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4955 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5838 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R Z6920 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z7631 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z180,Z3842,(R Z7841 u116 116),Z180⟩,⟨Z1236,(R Z5172 u106 106),Z1236,Z1236⟩,⟨Z2146,Z6232,Z2146,Z2146⟩,⟨Z2991,Z7113,Z2991,Z2991⟩⟩,⟨⟨(R u88 Z382 88),(R Z4274 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R Z5458 u96 96),Z1398,Z1398⟩,⟨Z2338,(R (R Z6604 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7249,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4630,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1723,(R Z5720 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2536 113),Z6791,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7394 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z864,(R Z4996 u76 76),Z864,Z864⟩,⟨Z1923,Z5972,Z1923,Z1923⟩,⟨Z2777,Z6974,Z2777,Z2777⟩,⟨Z3615,Z7666,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7748 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z979 20),(R Z5026 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u127 Z2834 127),(R (R Z7017 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z5352 u86 86) u96 96),Z1297,Z1297⟩,⟨Z2225,Z6348,Z2225,Z2225⟩,⟨(R u127 Z3049 127),Z7158,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4378 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5550,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u48 Z2361 48),(R Z6678 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3218 94),Z7279,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4827 u96 96),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1799,Z5758,Z1799,Z1799⟩,⟨(R u113 Z2577 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3432,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,Z7764,(R u1 Z45 1)⟩,⟨Z1063,(R Z5055 u76 76),Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6156,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2889 88),Z7041,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z284,(R (R Z4078 u76 76) u96 96),Z284,Z284⟩,⟨(R u94 Z1327 94),(R Z5381 u86 86),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2251,(R (R Z6465 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3092,(R Z7183 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨(R u94 Z1532 94),(R Z5599 u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6735,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7302 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4938 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R Z5797 u106 106),Z1834,Z1834⟩,⟨(R u20 Z2666 20),(R Z6901 u83 83),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3495,Z7576,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R Z5145 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z6206 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,(R Z7067 u83 83),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z5407 u86 86),Z1371,Z1371⟩,⟨(R (R Z2292 u76 76) u106 106),Z6552,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3124,(R (R Z7220 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z581,(R Z4544 u96 96),Z581,Z581⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5661 u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),Z6763,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z7359 u83 83) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4970 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1894,(R Z5844 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z6929 u83 83) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7647,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3858,(R Z7850 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1259,(R Z5177 u106 106),Z1259,Z1259⟩,⟨Z2150,(R Z6260 u83 83),Z2150,Z2150⟩,⟨Z3002,Z7117,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z393 88),(R Z4282 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1402 20),(R Z5510 u96 96),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2342,Z6624,Z2342,Z2342⟩,⟨Z3183,Z7253,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z658 79),(R Z4666 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,(R (R Z5725 u96 96) u106 106),Z1736,Z1736⟩,⟨Z2541,Z6817,Z2541,Z2541⟩,⟨Z3327,Z7411,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5004 u76 76) u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1931,(R (R Z6001 u40 40) u104 104),Z1931,Z1931⟩,⟨Z2782,(R Z6979 u116 116),Z2782,Z2782⟩,⟨Z3619,(R (R Z7672 u40 40) u104 104),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7680,(R u1 Z12 1)⟩,⟨(R Z914 u84 84),(R (R Z5010 u76 76) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1942,Z6030,Z1942,Z1942⟩,⟨Z2796,Z6996,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,(R Z5326 u86 86),Z1265,Z1265⟩,⟨Z2155,(R Z6276 u83 83),Z2155,Z2155⟩,⟨Z3013,(R Z7134 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),(R Z4302 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,(R Z5532 u96 96),Z1407,Z1407⟩,⟨Z2348,(R (R Z6638 u40 40) u104 104),Z2348,Z2348⟩,⟨(R Z3199 u30 30),(R Z7262 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z676,Z4690,Z676,Z676⟩,⟨Z1761,(R (R Z5735 u96 96) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2546 49),Z6823,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,Z7425,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R (R Z7753 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z990 20),(R (R Z5037 u76 76) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1973 u104 104),Z6096,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2847 127),Z7027,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z262,(R Z4008 u96 96),Z262,Z262⟩,⟨(R Z1309 u30 30),(R (R (R Z5366 u86 86) u96 96) u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2238,Z6420,Z2238,Z2238⟩,⟨(R u127 Z3061 127),Z7165,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R Z4428 u96 96),Z471,Z471⟩,⟨(R Z1470 u30 30),Z5558,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2368,Z6712,Z2368,Z2368⟩,⟨(R u94 Z3223 94),Z7286,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z719,(R Z4869 u106 106),Z719,Z719⟩,⟨Z1814,(R Z5769 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2598 49),(R Z6875 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,Z7481,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z5083 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2095,Z6174,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z7048,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4094 u76 76) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1332 94),(R Z5388 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2256,Z6473,Z2256,Z2256⟩,⟨Z3107,Z7189,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z550 79),(R Z4518 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5606 u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6747,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3257 127),(R Z7333 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4944 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1853,Z5805,Z1853,Z1853⟩,⟨(R u49 Z2706 49),Z6909,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3527,Z7604,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3823,(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z139 u83 83)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5156,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2139,Z6216,Z2139,Z2139⟩,⟨Z2978,Z7098,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z4178,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,(R Z5432 u96 96),Z1390,Z1390⟩,⟨(R Z2318 u47 47),Z6568,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3152 127),Z7228,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z591,Z4590,Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5708 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6775 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4981 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,(R Z5852 u106 106),Z1906,Z1906⟩,⟨Z2762,Z6941,Z2762,Z2762⟩,⟨Z3589,(R (R Z7653 u40 40) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7685 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z925 20),(R Z5015 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1955,(R Z6040 u83 83),Z1955,Z1955⟩,⟨(R Z2803 u86 86),Z7005,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R Z5338 u86 86),Z1282,Z1282⟩,⟨(R Z2211 u47 47),Z6312,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3017 u106 106),Z7141,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4318,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1411 20),(R Z5537 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u48 Z2352 48),(R (R Z6650 u40 40) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3208,Z7267,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4740 u76 76) u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1770,(R Z5741 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2550 49),Z6828,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7432,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7757,(R u1 Z38 1)⟩,⟨Z1025,(R Z5042 u76 76),Z1025,Z1025⟩,⟨Z1990,(R Z6108 u83 83),Z1990,Z1990⟩,⟨Z2859,Z7032,Z2859,Z2859⟩⟩,⟨⟨Z270,(R Z4050 u76 76),Z270,Z270⟩,⟨(R u94 Z1319 94),(R (R Z5371 u86 86) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u48 Z2243 48),Z6432,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3071,(R Z7171 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z483,Z4462,Z483,Z483⟩,⟨(R u94 Z1480 94),(R Z5567 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2384,Z6716,Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z7291 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4888 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1820,Z5781,Z1820,Z1820⟩,⟨(R (R Z2645 u83 83) u116 116),Z6884,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3462,Z7488,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7799 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1083,Z5113,Z1083,Z1083⟩,⟨Z2108,Z6186,Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z7052,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,(R Z4102 u76 76),Z300,Z300⟩,⟨Z1341,(R (R Z5397 u86 86) u106 106),Z1341,Z1341⟩,⟨(R u48 Z2260 48),Z6480,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3116,Z7197,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4526 u96 96) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5615,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z6754,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7339 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4949 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1868 u116 116),Z5816,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2719 49),Z6915,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R (R Z7617 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3830,Z7835,(R u20 Z161 20)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5163,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2143,Z6226,Z2143,Z2143⟩,⟨Z2987,Z7108,Z2987,Z2987⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4266 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,(R Z5454 u96 96),Z1395,Z1395⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z7235 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4616,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6784,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R (R Z7389 u83 83) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1919,Z5946,Z1919,Z1919⟩,⟨Z2773,Z6969,Z2773,Z2773⟩,⟨Z3595,Z7663,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7743,(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R (R Z5022 u76 76) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1959,Z6064,Z1959,Z1959⟩,⟨(R u63 Z2814 63),Z7012,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z5346 u86 86),Z1287,Z1287⟩,⟨Z2219,Z6334,Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R Z5544 u106 106),Z1424,Z1424⟩,⟨Z2358,Z6668,Z2358,Z2358⟩,⟨(R u94 Z3213 94),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4819 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1796,Z5753,Z1796,Z1796⟩,⟨(R u113 Z2574 113),(R Z6845 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3417,(R (R Z7454 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7761,(R u1 Z42 1)⟩,⟨Z1038,(R Z5049 u76 76),Z1038,Z1038⟩,⟨Z2016,(R (R Z6144 u40 40) u104 104),Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R Z7037 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z275,(R Z4066 u76 76),Z275,Z275⟩,⟨Z1323,(R Z5376 u86 86),Z1323,Z1323⟩,⟨(R u48 Z2248 48),Z6460,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3086,(R Z7178 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4478,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1490,(R Z5587 u96 96),Z1490,Z1490⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6728 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7297 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4918 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨(R u20 Z2657 20),Z6896,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3488,Z7573,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7813,(R u1 Z92 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5141 u96 96) u106 106),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2128,Z6200,Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4126 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,(R (R Z5402 u86 86) u106 106),Z1364,Z1364⟩,⟨(R (R Z2289 u106 106) u112 112),Z6540,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3121 u116 116),Z7215,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z577,(R Z4534 u96 96),Z577,Z577⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5633 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2516 49),Z6760,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),(R Z7356 u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4966 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1873,(R Z5840 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2733 113),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,Z7644,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3847,(R Z7843 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1241,(R Z5173 u106 106),Z1241,Z1241⟩,⟨Z2147,(R Z6244 u83 83),Z2147,Z2147⟩,⟨Z2992,Z7114,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z385 88),(R Z4276 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1399 20),(R Z5459 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨Z3175,(R (R Z7250 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R Z4650 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1733,(R Z5722 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2537 113),Z6806,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7395 u83 83) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z875 20),(R Z5000 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨Z2778,(R (R Z6975 u40 40) u104 104),Z2778,Z2778⟩,⟨Z3616,(R (R Z7668 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7749 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R Z5027 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨(R u127 Z2837 127),(R (R Z7018 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,(R Z3911 u86 86),Z244,Z244⟩,⟨Z1298,(R (R Z5356 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z7159,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4380 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5552 u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2362 48),Z6688,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u94 Z3219 94),Z7282,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z714 94),Z4836,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1800,Z5759,Z1800,Z1800⟩,⟨(R Z2593 u116 116),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3433,(R (R Z7472 u40 40) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7765,(R u65 Z62 65)⟩,⟨Z1064,(R Z5056 u76 76),Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z6164,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2900 88),Z7043,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z286,(R (R Z4080 u76 76) u96 96),Z286,Z286⟩,⟨Z1328,(R (R Z5383 u86 86) u106 106),Z1328,Z1328⟩,⟨Z2252,(R (R Z6466 u40 40) u104 104),Z2252,Z2252⟩,⟨Z3094,(R Z7184 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z518 15),Z4506,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1533 94),(R Z5600 u96 96),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6736,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7303 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4939 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1838,(R Z5799 u106 106),Z1838,Z1838⟩,⟨(R u20 Z2667 20),Z6902,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3496,Z7577,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R (R Z7825 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),Z5148,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z6208 u40 40) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z7070,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z4146 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1377,(R Z5411 u86 86),Z1377,Z1377⟩,⟨(R (R Z2293 u76 76) u112 112),Z6556,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3127 63),Z7221,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R Z4548 u96 96),Z586,Z586⟩,⟨(R Z1629 u30 30),Z5663,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6764 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7361 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4972 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,(R Z5845 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z6931 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7648,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3860,(R Z7852 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1260,Z5184,Z1260,Z1260⟩,⟨Z2151,(R Z6264 u83 83),Z2151,Z2151⟩,⟨Z3004,(R (R Z7130 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4286 u86 86) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1403 20),(R Z5514 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2343,Z6628,Z2343,Z2343⟩,⟨Z3188,(R Z7254 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),(R Z4668 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,(R Z5727 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z6819,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z7416 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z889,(R (R (R Z5005 u76 76) u96 96) u106 106),Z889,Z889⟩,⟨Z1932,(R (R Z6004 u40 40) u104 104),Z1932,Z1932⟩,⟨Z2787,Z6980,Z2787,Z2787⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7681,(R u1 Z18 1)⟩,⟨(R Z915 u86 86),(R (R Z5011 u76 76) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1943,Z6032,Z1943,Z1943⟩,⟨Z2800,Z6997,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1267,(R (R Z5329 u86 86) u96 96),Z1267,Z1267⟩,⟨Z2156,(R Z6280 u83 83),Z2156,Z2156⟩,⟨(R Z3014 u106 106),Z7135,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4306 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1408 20),(R Z5533 u96 96),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u48 Z2349 48),(R (R Z6640 u40 40) u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3200 u30 30),Z7263,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z682,Z4698,Z682,Z682⟩,⟨(R Z1762 u106 106),(R (R Z5736 u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),Z6824,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R (R Z7427 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7754,Z35⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5039 u76 76) u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1974 u104 104),Z6098,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7028 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z263,Z4014,Z263,Z263⟩,⟨(R u94 Z1315 94),(R (R Z5367 u86 86) u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2240,(R (R Z6422 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3062 127),Z7166,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4438,Z472,Z472⟩,⟨(R Z1471 u30 30),(R Z5559 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2373,Z6713,Z2373,Z2373⟩,⟨Z3224,(R Z7287 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),(R Z4883 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R Z5772 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R Z6878 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7483 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R (R Z7780 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),(R Z5087 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2096,Z6176,Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z7049,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4096 u76 76) u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1333 94),(R Z5389 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2257,Z6474,Z2257,Z2257⟩,⟨Z3109,Z7190,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),(R Z4520 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5607 u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6749,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3258 127),(R Z7334 u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨(R u49 Z2707 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3528,(R (R Z7613 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R (R Z7831 u40 40) u104 104) u116 116),Z141⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5158 u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2140,Z6218,Z2140,Z2140⟩,⟨Z2981,(R (R Z7100 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u83 83),(R Z5436 u106 106),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R Z2319 u47 47),(R (R Z6576 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7231 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R Z4593 u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5710 u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6777 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4982 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5868,Z1911,Z1911⟩,⟨Z2767,(R Z6943 u116 116),Z2767,Z2767⟩,⟨Z3591,Z7655,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7687,(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R Z5016 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1956,Z6042,Z1956,Z1956⟩,⟨(R Z2804 u86 86),(R Z7006 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,(R (R Z5341 u86 86) u96 96),Z1283,Z1283⟩,⟨(R Z2212 u47 47),(R (R Z6322 u40 40) u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3018,Z7144,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1412 20),(R Z5540 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2354,(R (R Z6652 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u94 Z3210 94),Z7270,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4744 u76 76) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1783,(R Z5750 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6839,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z7433,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7758,(R u1 Z39 1)⟩,⟨Z1027,(R Z5044 u76 76),Z1027,Z1027⟩,⟨(R (R Z2001 u40 40) u47 47),Z6124,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2860,(R Z7034 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z271,(R (R Z4058 u76 76) u86 86),Z271,Z271⟩,⟨(R u94 Z1320 94),(R (R Z5372 u86 86) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2245,Z6444,Z2245,Z2245⟩,⟨Z3073,(R Z7173 u83 83),Z3073,Z3073⟩⟩,⟨⟨Z484,Z4466,Z484,Z484⟩,⟨(R u94 Z1481 94),(R Z5570 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2394,Z6719,Z2394,Z2394⟩,⟨(R u63 Z3237 63),Z7292,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4910 u76 76) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨Z2652,Z6889,Z2652,Z2652⟩,⟨Z3463,Z7568,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z1086,(R Z5120 u106 106),Z1086,Z1086⟩,⟨Z2121,Z6188,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z7053 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4114 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R (R Z5398 u86 86) u106 106),Z1343,Z1343⟩,⟨(R u48 Z2261 48),(R Z6482 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3118 u116 116),Z7198,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4528 u96 96) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5618 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6755,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R (R Z7340 u83 83) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4950 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5818 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2727 113),Z6916,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,Z7621,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z163,Z3831,Z7836,Z163⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5164,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2144,Z6228,Z2144,Z2144⟩,⟨Z2989,(R (R Z7111 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4270 u86 86) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),(R Z5455 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2330,Z6600,Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z7236,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4617,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5718 u96 96) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7390 u83 83),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4991 u76 76) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,Z5964,Z1920,Z1920⟩,⟨Z2774,Z6972,Z2774,Z2774⟩,⟨Z3613,(R Z7664 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7744,(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R Z5023 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨(R u63 Z2815 63),Z7014,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z5349 u86 86),Z1288,Z1288⟩,⟨Z2223,Z6336,Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R (R Z7156 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5546,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2359 48),Z6672,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3214,(R (R Z7276 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u94 Z709 94),Z4821,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1797,(R Z5754 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2575 113),Z6847,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z7458 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7762,(R u1 Z43 1)⟩,⟨Z1046,(R Z5050 u76 76),Z1046,Z1046⟩,⟨(R Z2024 u104 104),Z6148,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7038,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z277,(R Z4070 u76 76),Z277,Z277⟩,⟨(R u94 Z1325 94),(R Z5379 u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u48 Z2249 48),Z6462,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3087,(R Z7179 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4482,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1493,(R Z5591 u106 106),Z1493,Z1493⟩,⟨(R Z2398 u112 112),Z6729,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3250 127),(R Z7298 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4920 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1832,(R Z5789 u106 106),Z1832,Z1832⟩,⟨Z2664,Z6897,Z2664,Z2664⟩,⟨Z3491,Z7574,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R (R Z7819 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5142 u96 96),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2130 u106 106),Z6202,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),(R Z7062 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4130,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5403 u86 86),Z1366,Z1366⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6544 u40 40) u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3122 u116 116),Z7217,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z579,(R Z4536 u96 96),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2517 49),(R Z6761 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),(R Z7357 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4968 u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R Z5841 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6927 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R (R Z7645 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3848,Z7845,(R Z190 u84 84)⟩,⟨Z1242,(R Z5175 u106 106),Z1242,Z1242⟩,⟨Z2148,(R Z6248 u83 83),Z2148,Z2148⟩,⟨Z2995,(R Z7115 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z390,(R Z4278 u86 86),Z390,Z390⟩,⟨Z1400,Z5464,Z1400,Z1400⟩,⟨Z2340,Z6612,Z2340,Z2340⟩,⟨Z3177,Z7251,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4652 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1734,(R Z5723 u96 96),Z1734,Z1734⟩,⟨(R u113 Z2538 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R (R Z7396 u83 83) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z5002 u76 76) u96 96),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1929,Z5984,Z1929,Z1929⟩,⟨Z2779,Z6976,Z2779,Z2779⟩,⟨Z3617,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3683,(R (R Z7750 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z984 20),(R Z5028 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1970,Z6086,Z1970,Z1970⟩,⟨(R u127 Z2840 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3951,Z247,Z247⟩,⟨Z1302,(R (R Z5363 u86 86) u96 96),Z1302,Z1302⟩,⟨Z2235,Z6404,Z2235,Z2235⟩,⟨(R u127 Z3051 127),(R Z7160 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4390,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5553,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2363 48),Z6696,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3220,Z7283,Z3220,Z3220⟩⟩,⟨⟨Z715,(R Z4842 u106 106),Z715,Z715⟩,⟨Z1808,Z5760,Z1808,Z1808⟩,⟨Z2594,(R (R Z6867 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3434,(R (R Z7473 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7766 u116 116),(R u65 Z63 65)⟩,⟨Z1065,(R (R Z5077 u86 86) u96 96),Z1065,Z1065⟩,⟨Z2029,Z6166,Z2029,Z2029⟩,⟨(R (R Z2906 u104 104) u116 116),Z7044,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z288,(R Z4084 u76 76),Z288,Z288⟩,⟨Z1329,(R Z5384 u86 86),Z1329,Z1329⟩,⟨(R u48 Z2253 48),(R (R Z6468 u40 40) u104 104),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3096,(R (R Z7185 u83 83) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),Z4510,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1536 94),(R (R Z5601 u96 96) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6738,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7304 u83 83) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u40 40),(R Z5800 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2668,Z6904,Z2668,Z2668⟩,⟨Z3510,(R (R Z7590 u40 40) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R (R Z7826 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z5150 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,Z6210,Z2135,Z2135⟩,⟨Z2966,(R Z7079 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),(R Z4148 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1383,(R Z5416 u86 86),Z1383,Z1383⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6558 u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),Z7222,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z587,(R Z4550 u96 96),Z587,Z587⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5680 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2526 113),(R Z6767 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4973 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1899,(R Z5846 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2745 113),Z6934,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,(R Z7649 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1261,Z5186,Z1261,Z1261⟩,⟨Z2152,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2152,Z2152⟩,⟨Z3006,Z7131,Z3006,Z3006⟩⟩,⟨⟨(R Z401 u104 104),(R Z4290 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1404,Z5515,Z1404,Z1404⟩,⟨Z2344,(R (R Z6632 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3189,Z7255,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z660 79),(R Z4670 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1750,(R Z5730 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2543 49),Z6820,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7420 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5006 u76 76) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1933,Z6012,Z1933,Z1933⟩,⟨Z2790,Z6981,Z2790,Z2790⟩,⟨Z3632,Z7676,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29067 ok29067)
