import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 8707854088174666743850) (lf 57349)) (node (lf 8191210140627507527822) (lf 8855220860888101011472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 1099005865245966440) (lf 8389533805) (lf 8389533805))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 1044946171204288572) (lf 9740205138888510980100)) (node (lf 1433647) (lf 981890277923356696) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 860280996711710732) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936101522781667380) (lf 9003001974662858768392) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10035172900632860393480) (lf 927831143905607708) (lf 9003056058540317540434) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 138550143057966) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 127556167467044) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 990873288056274964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598984) (lf 900827140743299136) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 6715425586424339398702) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 127556167467068) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 111055640952868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3293511) (lf 127555295051826) (lf 1335431)) (node (lf 15100813457) (lf 7896071233846752313360) (lf 15100813457) (lf 15100813457)) (node (lf 15638012041) (lf 963880277192114248) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 81372987424776) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3506557) (lf 9002902928456405270596) (lf 5033271307)) (node (lf 16174669969) (lf 10469670940) (lf 16174669969) (lf 16174669969)) (node (lf 12544308438262509879316) (lf 945860934504169484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023667) (lf 990868890009763852) (lf 2023667) (lf 2023667))) (node (node (lf 5570453523) (lf 12215148598) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 12214501430) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 1099000915765919782) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204256988) (lf 7231952420594004721684) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 819754093865517108) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 1062957277017636932) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408153) (lf 1062958370958917668) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 8117450199120411656248) (lf 4630683653)) (node (lf 30239724199943) (lf 11677319192) (lf 30239724199943) (lf 30239724199943)) (node (lf 5033730061) (lf 860268901815189512) (lf 5033730061) (lf 5033730061)) (node (lf 1657386792662171752) (lf 9002812823478508863496) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957195) (lf 927831143100301328) (lf 8707908145663846449220) (lf 1140957195)) (node (lf 133603213615283) (lf 7084387479601361141788) (lf 133603213615283) (lf 133603213615283)) (node (lf 15034138824) (lf 882810540257738772) (lf 15034138824) (lf 15034138824)) (node (lf 2105589) (lf 945832893065166860) (lf 2105589) (lf 2105589))) (node (node (lf 83417800140907063963435012) (lf 14362894422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 12885590080) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695200) (lf 1004410480989077554) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 9002893894868871446548) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 9663873040) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 13556768842) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 1099005860212703268) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8707854095871248138296) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 864790088797028376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717199) (lf 12818907144) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 107761266884616) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 117658683621400) (lf 134153975529546) (lf 5301739535)) (node (lf 29140480991253) (lf 1080949679992766492) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 105015708942372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 8707773006888699510796) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 1008905283517022260) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 138552290541646) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 91263491948580) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 8855139796094808195088) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 1080962874132299828) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 15571083368) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 9002920926362240368678) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 9002839868166017318962) (lf 90119)) (node (lf 4362346525) (lf 7379508356586416799760) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 981886979388637242) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484331) (lf 5460866824533992112136) (lf 16980484331) (lf 16980484331))) (node (node (lf 110510650499207) (lf 3506545) (lf 15838576700) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 1008919572671741976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 105012756185100) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549875) (lf 7231790286609372577804) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 1008895937198424092) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098979476296319124) (lf 109963242962996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510321693) (lf 1004400584578973734) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245805) (lf 91269397528596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 1008911880586788928) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 810743596075876398) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 891820491177246788) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 134148203708452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8707854092572713254962) (lf 1335443)) (node (lf 319523) (lf 1008885487811330064) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 963883575726997582) (lf 7181295691) (lf 7181295691)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 80396297311661228071944203) (lf 3506559) (lf 9002920942854914785348) (lf 80396297311661228071944203)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248672278) (lf 1062954524816015372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 747674507984289804) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 12885426211) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 891817740988891178) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 9002839851673342902292) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025421) (lf 123156241842260) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564847) (lf 7084387492795500675124) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 909835989198389318) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 1062960569982205988) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 9002902921859335503928) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 12885426200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315628101) (lf 1004393985495842824) (lf 7315628101) (lf 7315628101)) (node (lf 132507192107241) (lf 101164197019656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 1080953530431176720) (lf 115462009143366) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 8855274910680699322396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007225) (lf 107761535320076) (lf 2007225) (lf 2007225))) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511056563710617616408) (lf 131954281152576) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101304993) (lf 12819251250) (lf 15101304993) (lf 15101304993)) (node (lf 1958079) (lf 115458653700116) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 927820693310210064) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 900818887158333492) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800392) (lf 1044946177043005514) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3162407) (lf 828753594928267302) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 13153894460) (lf 11208351879)) (node (lf 12550791339) (lf 981883680853491736) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998050958) (lf 1004418174752014344) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 9002893888271801679880) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 123158389325848) (lf 120960372670546) (lf 5301985295)) (node (lf 33538930286613) (lf 9298167905236374257692) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 107764957872164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 127552744914956) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 878304194132918326) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 16107044948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 14966784056) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 97860561813540) (lf 2105537) (lf 2105537))) (node (node (lf 1319063) (lf 102264245534736) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 8855419039062914973748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 16376127604) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 129753513033766) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1062947375842558002) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 8264952072126085890064) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147973) (lf 900825484228100160) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 7453115184498247565320) (lf 16980484325) (lf 16980484325))) (node (node (lf 900799099506311300) (lf 3309941) (lf 1098993765584617532) (lf 900799099506311300)) (node (lf 11745419407) (lf 1080987063388209176) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 1004410478438940684) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549813) (lf 747674506507878412) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 1134996726765027356) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 1004411579695415334) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 6789203541226405904404) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 109956800512035) (lf 10537361555) (lf 10537361555)) (node (lf 11658630518499585720348) (lf 7379562416274619760686) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564517) (lf 13154902084) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 945863679390810148) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3440975) (lf 891813885987225656) (lf 872488965)) (node (lf 1400995) (lf 810733698323546136) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 1135026961187029076) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 9127100424) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 129755526299716) (lf 13624254603)) (node (lf 92484965266054652776169490) (lf 7084360458003596869660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430134423) (lf 105013292859412) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 828739301277106188) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 12482936890) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 990896932791222314) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 945837291111677972) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 8043618184630142189620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 14966898758) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 15570108452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 9002920936257845018680) (lf 882786900221427845)) (node (lf 819750800901554310) (lf 14362001432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495254456089526340) (lf 105012487749640) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 17248952557) (lf 891787497708158984) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 548888) (lf 134153707094086) (lf 86321394720901)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 1908921) (lf 8707745985290935238668) (lf 1908921) (lf 1908921))) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 117661166649416) (lf 106115288719541) (lf 106115288719541)) (node (lf 942181) (lf 1062954527366152242) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 134150351650836) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 85771570872336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 8855337974269622157364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 14094426194) (lf 15638257865) (lf 15638257865)) (node (lf 3309863) (lf 11140562982) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1098986069003108412) (lf 13356032135)) (node (lf 15772115115) (lf 900819985864507416) (lf 15772115115) (lf 15772115115)) (node (lf 50033618231379) (lf 1062954524547579912) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 8707773004689676255240) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 13087506460) (lf 127558113624156) (lf 13892722831)) (node (lf 64325255864341) (lf 105564793733166) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 111063492804644) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 8707854071681992327180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 963877534855512118) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 1099000916973879352) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1044932977064558628) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 9664364560) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 837769591886659638) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 1044950575089516626) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 1062942977796046890) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 108863597101106) (lf 1335429)) (node (lf 10805813393) (lf 7084387473004291375120) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 1008911876090396736) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211047) (lf 666607514057605128) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 3187075) (lf 1099005860212703292) (lf 1138699)) (node (lf 8781505959233624260750) (lf 102265050841116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 9395757068) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 882782497342259212) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 12080021539) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 102266795671606) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766813) (lf 14966636582) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 7748434233061047418900) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 1008916280780783688) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 8265069182209072152622) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1004418178778546244) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 1098986069003108388) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 1098979471933276216) (lf 1409392645)) (node (lf 1315106069256880132) (lf 85767544340504) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053962173196812426) (lf 107764958093380) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 7305676339897124077576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 819744752043212816) (lf 9002956971651933814852) (lf 13624369291)) (node (lf 102816619602099) (lf 8264952078723155656732) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101255881) (lf 1004396185324437524) (lf 15101255881) (lf 15101255881)) (node (lf 2023657) (lf 8117396131735627300876) (lf 2023657) (lf 2023657))) (node (node (lf 29139004497941) (lf 1597524) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 131953878499386) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 860288695843356722) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 107762072190996) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1080987068958376032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526433) (lf 7379562419573154644020) (lf 12953526433) (lf 12953526433)) (node (lf 16577781959) (lf 1062972120894373958) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 1098993765584617508) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 129754720993336) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 16912449560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 891817738707189768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 1044909887320457224) (lf 7986913395) (lf 7986913395))) (node (node (lf 702640716170477700) (lf 113254932439064) (lf 115462277578826) (lf 702640716170477700)) (node (lf 64325255864371) (lf 9298059818845317169180) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 122606686879780) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 8560181039900245147660) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733704834072708) (lf 878301994975412276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 13825114190) (lf 105565532897460) (lf 105565532897460)) (node (lf 843811) (lf 122607895019576) (lf 843811) (lf 843811)) (node (lf 8657969217) (lf 8560280123490093989908) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 7084252365015470014480) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 8855364995867386429492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 14764728412) (lf 16175145161) (lf 16175145161)) (node (lf 3244331) (lf 9002893904764476096550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133315338247) (lf 3342697) (lf 1044943972181000252) (lf 40133315338247)) (node (lf 1941675) (lf 1135009369000722456) (lf 1941675) (lf 1941675)) (node (lf 102158438020455122562727954) (lf 1004384090159480844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 134155988795496) (lf 13892706439)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294557) (lf 1826852) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 801722100888141844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338296188937) (lf 864793393975787578) (lf 31338296188937) (lf 31338296188937)) (node (lf 1126004372998013082) (lf 138553095848026) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 1564732) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 990893079265738788) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 131951059927056) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 8855401025763917086774) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 108863060230186) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 9003056036550084984874) (lf 90117)) (node (lf 1318945) (lf 6715425569931664982032) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8855301948771138011194) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 1099005860212703327) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740205143286557491204) (lf 3375473) (lf 14093533244) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 1008911876090232856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 860285394758287372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724904574675183108148) (lf 9003056017858387312648) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1224988445433233416) (lf 107212853379100) (lf 9003056064037875679324) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057749) (lf 129757338239012) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 1044916484390027284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345582600) (lf 105558753935395) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 7084360467899201519662) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 129749620613180) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 491556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3342663) (lf 129754318340146) (lf 1597575)) (node (lf 15101075617) (lf 8043645186436697161744) (lf 15101075617) (lf 15101075617)) (node (lf 1044945627757707400) (lf 981894675970031688) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194347) (lf 7748299118475156291592) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 3539325) (lf 111063828348996) (lf 2885804043)) (node (lf 1581201) (lf 117658213859356) (lf 1581201) (lf 1581201)) (node (lf 12544308438262509764628) (lf 1004418175020449804) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023655) (lf 1044912086343516172) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 860288695306485802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 101165002326036) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1080977173353726030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 8043600170231632674868) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1062972120760156228) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 13556596772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 8707746009480191049784) (lf 4630814725)) (node (lf 56628540203047) (lf 12080021528) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628107) (lf 1004384089891045384) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 828737102253850632) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946263563) (lf 981874338628845584) (lf 9003056050843736145988) (lf 1946263563)) (node (lf 102816619585683) (lf 7379535384781250838556) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1004410478975811604) (lf 1794139) (lf 1794139)) (node (lf 17248985273) (lf 1098955282677465100) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980732527781374738436) (lf 14631067738) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 117660629778496) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695200) (lf 891817741525762098) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 108861583835156) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 783705503086870544) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 8855301945472603127860) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 14966931530) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260709) (lf 1099008059235991588) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 9003002001051137835064) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 900818886352863256) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 9127583752) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 7748515291257270468616) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 117660831105048) (lf 8707854105766852788298) (lf 3154239499)) (node (lf 64324987412517) (lf 1134992876326518812) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 122607894986788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 9002920912068589207564) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 1080962877555081268) (lf 3691175955) (lf 3691175955)) (node (lf 67624059232299) (lf 14362001492) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925349) (lf 909832140437930040) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 11140382756) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 95667175669776) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 1135006070466052148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960491) (lf 15839256684) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 115459861659686) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 882803388063383602) (lf 155655)) (node (lf 6509830173) (lf 7600869285471334072336) (lf 6509830173) (lf 6509830173)) (node (lf 57729259970569) (lf 1008908577555513402) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 630578717038575624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110510650499205) (lf 3539313) (lf 16375513148) (lf 110510650499205)) (node (lf 11745452199) (lf 1080977167783411736) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 76972189777932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 81373255860236) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956877) (lf 1008913529384468508) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 113261777895476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 1004403883113906214) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 7748380189865518874644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 1080969474624847936) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 8043591159733843034158) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 1004411581708681284) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 891820483057057828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3490125) (lf 9003001997752602951730) (lf 1597587)) (node (lf 352291) (lf 8855446040869469945872) (lf 352291) (lf 352291)) (node (lf 7181393995) (lf 1008919572671791182) (lf 7181393995) (lf 7181393995)) (node (lf 16040943823) (lf 801715503818375176) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3539327) (lf 115461874925636) (lf 9597722763)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 1062972117002059788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 91268860657676) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 105565599039546) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 12819185706) (lf 794719) (lf 794719)) (node (lf 974959) (lf 882786895388966932) (lf 974959) (lf 974959))) (node (node (lf 33537319477269) (lf 123158389325908) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581121) (lf 7379535397975390371892) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663)) (node (lf 3277083) (lf 1098989367538040868) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 111063023042616) (lf 10000375941)) (node (lf 100617059360903) (lf 13422362648) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 860280996443275272) (lf 6241689613) (lf 6241689613)) (node (lf 16175194349) (lf 7748461248061741924360) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720907) (lf 107212852920344) (lf 120959567364166) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 9297996768450533867548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 12819005460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105577) (lf 7748515293456293724172) (lf 2105577) (lf 2105577))) (node (node (lf 83418980840616371656237060) (lf 16107462768) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1405158271937331252) (lf 138551351017536) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1153045214564941984) (lf 11946156082) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1827007) (lf 120956211920916) (lf 1827007) (lf 1827007))) (node (node (lf 121506572181645) (lf 79170474541072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 7896107282434980642868) (lf 1728707) (lf 1728707)) (node (lf 1621357445551784008) (lf 1062960575552520266) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 945863679390810172) (lf 13355835527)) (node (lf 11745452171) (lf 1008905279020367896) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998018190) (lf 990896930509520904) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 108860778528776) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 131954482479128) (lf 127557442535506) (lf 9731956875)) (node (lf 64325524332597) (lf 98967723868206) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 122608700391460) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 129751768203276) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 864791194952532022) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 1044940129259290680) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 882803388063301668) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319055) (lf 105562780467216) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 8855446060660679245876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 16375513183) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 9002956955159259398182) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1098976173398392882) (lf 1106053)) (node (lf 4362346513) (lf 8855247882485865283600) (lf 4362346513) (lf 4362346513)) (node (lf 110514274869385) (lf 9298059838636526469184) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 109960357789828) (lf 3342709) (lf 1044956066809086012) (lf 109960357789828)) (node (lf 16040452263) (lf 95667980976156) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158341) (lf 891817738975625228) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 801717702841630732) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715081) (lf 1135014318951071772) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 123157382692916) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 1004413778718703654) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 801722101559345172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 109964249694280) (lf 10537361547) (lf 10537361547)) (node (lf 11658900736126696767540) (lf 7600923345159537033262) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6778560549) (lf 13154115652) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 990899676335603748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 12348522552) (lf 1409359877)) (node (lf 1466531) (lf 837755296490422296) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 1135030259721961556) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 1044909887320260616) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 878287698908119056) (lf 134153572876356) (lf 11476787339)) (node (lf 92487031319406406334308386) (lf 7379508363183486566428) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16577650887) (lf 122605478903828) (lf 16577650887) (lf 16577650887)) (node (lf 16577896681) (lf 7231952416195958210572) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161436819) (lf 13825761358) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 117660227125306) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 990873288056471572) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1080981571400237142) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 8264979113515059462196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 1004418178912763974) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 15838576676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3391835) (lf 115461069619256) (lf 1105927)) (node (lf 1035927981531652258) (lf 14630469656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495245658788495372) (lf 122604673794056) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 17248952553) (lf 909801896486076424) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940485) (lf 1597464) (lf 8707809067571555745862) (lf 9731940485)) (node (lf 33538930286643) (lf 8855301932278463594524) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139083) (lf 1062954525352886292) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153056760913526968) (lf 9002893890470824935436) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 85771907383428) (lf 878301994572759086) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639157) (lf 123158724870216) (lf 12416639157) (lf 12416639157)) (node (lf 876647) (lf 1062972119552196658) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 8117513229723985657876) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084556) (lf 6420169578360718196752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571875973) (lf 9298059832039456702516) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175145189) (lf 14093639762) (lf 16175145189) (lf 16175145189)) (node (lf 3326247) (lf 1062940778772791334) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 909835981346619452) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 100061195714584) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222141603906) (lf 1098983321566609416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 115457848393736) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 129757136912476) (lf 11745222795)) (node (lf 33538661720085) (lf 109962840309806) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 122609103093796) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 981891933365026870) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 138552827412566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 107764957872188) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1098976173398310948) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 117657408552976) (lf 1269903) (lf 1269903)) (node (lf 127007083520135) (lf 8264979114614571089974) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 1062972121699680338) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 7305793452179133595690) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 9002902918560800620594) (lf 1597573)) (node (lf 12953329821) (lf 837748701165731856) (lf 12953329821) (lf 12953329821)) (node (lf 15638012101) (lf 1135012667535818816) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 3219847) (lf 1099008059235991612) (lf 1006739467)) (node (lf 1581231) (lf 105563585773596) (lf 1581231) (lf 1581231)) (node (lf 51132995510293) (lf 12818939916) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 909804095509135372) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 12080930868) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 105565330604086) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103322218653) (lf 1004418176765280294) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 8560090972305744085012) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 1135017070347386952) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 6863008549512073887796) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 990899682979577924) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 909835981346619428) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 7453367412465659838520) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 981870486713761816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 122608834625599) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 93467615510536) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 837759150552727568) (lf 8560280149878373056580) (lf 13624500363)) (node (lf 100617462112403) (lf 8855247889082935050268) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843415) (lf 860285395295158292) (lf 1843415) (lf 1843415)) (node (lf 16577798329) (lf 8707691942095406694412) (lf 16577798329) (lf 16577798329))) (node (node (lf 46731190542357) (lf 14362001443) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 138550948364346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1004403883919212594) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 7748515297854340235284) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 1135030264486920288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 7600923348458071916596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 1098987173548294214) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 1062970465587003428) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 134152767569976) (lf 4764803079)) (node (lf 1400875) (lf 810743593928343576) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 1004411577682149384) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 1062924286098374664) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 113254932701208) (lf 120959835799626) (lf 1171471)) (node (lf 33538661834789) (lf 927827290783072284) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410684874907) (lf 105014769303588) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266875) (lf 9002902897670079692812) (lf 8255266875) (lf 8255266875))) (node (node (lf 98966516703364) (lf 900827139937992756) (lf 98966516703364) (lf 98966516703364)) (node (lf 1531963) (lf 117661569302606) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 882810542673657912) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 9003001981259928535060) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 702640712344371216) (lf 270359) (lf 270359)) (node (lf 1026930679425286276) (lf 963869282075836468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 14967079004) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260715) (lf 108862791794726) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852209159) (lf 3539307) (lf 1098987168514752572) (lf 40133852209159)) (node (lf 15906201741) (lf 900825483422728216) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222074355730) (lf 105012755988492) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 134156257230956) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 119858445107246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369947) (lf 115461539381284) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 882786895388770324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330320810210796666888) (lf 1008908582051905594) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 131956428636256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 778300) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 1098979471933243428) (lf 3482023) (lf 3482023))) (node (node (lf 1564823) (lf 138548129792016) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 7379562422871689527354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1098999268176199772) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 8560181056392919564330) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 828760191998033970) (lf 155653)) (node (lf 2214830105) (lf 6862999522521609830416) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 900822185693216826) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 1099008064269221996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9740205143287027277830) (lf 3457393) (lf 14764703804) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 1135012667535654936) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 860288693293219852) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 9003074032256896827400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784716) (lf 963877533110681628) (lf 9003074085033454960744) (lf 1224996691971784716)) (node (lf 101167217918100) (lf 102266661453876) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332555767837) (lf 134153237332004) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 1098959680723779604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 105558753960000) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 7379508373079091216430) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 134153237332028) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 120952453562404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3424585) (lf 134152364916786) (lf 1204363)) (node (lf 1008911880453062800) (lf 8265006115321614434320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 1008916274136907848) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 8117233999950018412552) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3359103) (lf 8117477227315245695044) (lf 2885902347)) (node (lf 1974465) (lf 119857237147676) (lf 1974465) (lf 1974465)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 1062926485121433612) (lf 2023639) (lf 2023639))) (node (node (lf 10403094675) (lf 12483584058) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 882810541734133802) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 7748461254658811691028) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 8264961099116549947444) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1098986074036666436) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 945866977925742628) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9002893914660080746552) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 12214255640) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6241738765) (lf 105012487553032) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200723048) (lf 7231952413996934955016) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140957189) (lf 1008895936393117712) (lf 9003074065242245660740) (lf 1140957189)) (node (lf 133603213631667) (lf 837755298235498524) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 2007273) (lf 7305793435686459179020) (lf 2007273) (lf 2007273))) (node (node (lf 83418980840616371656237074) (lf 14631329882) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337444088922144) (lf 1004411580500721714) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023615) (lf 8117459186528457113620) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 810727101253746704) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040712) (lf 1004418179181199434) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309861) (lf 7231889380094826070054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 891820483057057852) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 927840484519739416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998051014) (lf 14966390792) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 8117450172732132589576) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 119859854393368) (lf 9003056054142271029322) (lf 5301723147)) (node (lf 64324987412501) (lf 8265123215508996046876) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 12818284580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 115458116829196) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1080971125033140276) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 14630469716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 12819300408) (lf 1990885) (lf 1990885)) (node (lf 2105585) (lf 11408850980) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614215221262) (lf 98965710602256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 9298122882434240004148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 15838576735) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 120957419880486) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 11945869362) (lf 155659)) (node (lf 2214797329) (lf 810727103401459728) (lf 2214797329) (lf 2214797329)) (node (lf 1477220814650114056) (lf 1135009369000935482) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177957) (lf 7231754255613330292744) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174032212100) (lf 3178869) (lf 990907372917112892) (lf 79174032212100)) (node (lf 11745452175) (lf 119852807913496) (lf 11745452175) (lf 11745452175)) (node (lf 51132995625029) (lf 122604942229516) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576181) (lf 7748299120674179547148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956873) (lf 1080953531236483100) (lf 9731956873) (lf 9731956873)) (node (lf 134152566751380) (lf 12080283700) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389369941) (lf 122606687060006) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 9002758786880050085908) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 8264952088618760306734) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1004413780731969604) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 9003056040948131495986) (lf 7158066364012550996100)) (node (lf 417827) (lf 10469212184) (lf 417827) (lf 417827)) (node (lf 58829174300683) (lf 1008923970718318676) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943791) (lf 882780298319003656) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 1335363) (lf 120959433146436) (lf 10403029131)) (node (lf 32439284441139) (lf 6715425576528734748700) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 1098983321835044876) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 801717703512834060) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 11409285162) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 909808493555843092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 131954482479188) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862567481) (lf 7600896326860307644468) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040927463) (lf 13289119814) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 14093533220) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 8117477220718175928376) (lf 13221601413)) (node (lf 127005875364007) (lf 13825064984) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315431437) (lf 860285394489851912) (lf 7315431437) (lf 7315431437)) (node (lf 16175194345) (lf 9002839845076273135624) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940491) (lf 286744) (lf 127556637229126) (lf 9731940491)) (node (lf 8929061900174174208146) (lf 7379562406379015110684) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439179) (lf 9932890132) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248886969) (lf 8117450174931155845132) (lf 17248886969) (lf 17248886969))) (node (node (lf 99516339626131) (lf 16107724912) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405154423445291032) (lf 113263120072776) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 127553281785876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 720662262378037388) (lf 1008885487810838544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 8043681235024925491252) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 1098989372571549770) (lf 16175145191) (lf 16175145191)) (node (lf 3227943) (lf 882796790993616934) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 990899676335603772) (lf 11208417415)) (node (lf 15772016811) (lf 1080962874132037656) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 1004423672310235144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 138551552344088) (lf 129756465823826) (lf 9731956871)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 108864469516324) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 134149814779916) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 900827140072210486) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 119861129461846) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1062954527768805432) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 11945787428) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564833) (lf 109960827043856) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 9298167918430513791028) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 16376389748) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 9003056034351061729318) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 107764085456946) (lf 1138821)) (node (lf 6509830161) (lf 9297969740255699828752) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 927847081992372288) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 109960827576454) (lf 3252619) (lf 1098999263142838332) (lf 109960827576454)) (node (lf 16040452239) (lf 98966515908636) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 1004411577950584844) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 828739301008506892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 720655664502898824) (lf 11678277678) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796951) (lf 131953475846196) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218715) (lf 12819152934) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 7231925398996240449556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 963880284506996808) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 7896071250339426730030) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15906709733) (lf 14966882372) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 1044942872669356068) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 990893079265771576) (lf 2483101701)) (node (lf 1315079680977813508) (lf 864776894657298456) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981897982089117834) (lf 9298167939321234718810) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 1098953083654012936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 10939924496) (lf 8117513256112264724548) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 810733700471226396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430036119) (lf 1004393986301149204) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 7453313345080875483148) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 119859250413626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1062972119015325738) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 1098959680723976212) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 1008926176385433690) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 8855274923874838855732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 16375513124) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 120958627840056) (lf 1006706695)) (node (lf 1035923583015338118) (lf 15033171992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495254456089526284) (lf 882810539452432392) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1153054011731837160) (lf 9127297032) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537279629) (lf 107214866432024) (lf 9003056051943247773766) (lf 10537279629)) (node (lf 31339638579237) (lf 9298023790048298139676) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733373595) (lf 1062972117538930708) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 108861046964236) (lf 2056315) (lf 2056315))) (node (node (lf 98966516703378) (lf 927848737299611694) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953526455) (lf 131954818023496) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 1099000916571226162) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 8560235087493820203028) (lf 8658067521) (lf 8658067521))) (node (node (lf 990878240020267148) (lf 6641530507245635469328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125357748953282) (lf 927840484922605620) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789388489) (lf 14966997074) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162411) (lf 107763280150566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3228009) (lf 13288128572) (lf 1122313)) (node (lf 8633913991695749628042) (lf 864793387331960856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 1099000913752653832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 120955406614536) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 878300893853155356) (lf 134155183489116) (lf 13892706443)) (node (lf 64325524299813) (lf 113261375242286) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241869909) (lf 1564708) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019261) (lf 9003056020057410568204) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759301641) (lf 1080963977066709046) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998078634) (lf 123159932829786) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 108864469516348) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 101159096746020) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 119856431841296) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 7379562420672666271798) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1098993770618060882) (lf 16846250187) (lf 16846250187)) (node (lf 3178809) (lf 107763548586026) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 9002920932959310135346) (lf 1138823)) (node (lf 15100813469) (lf 7600923328666862616592) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 9298167925027583557696) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 666607515668217864) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 3391869) (lf 108864805060676) (lf 1812045835)) (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 9396019212) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798679) (lf 9395535884) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422773267) (lf 12080144436) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 138553499295962) (lf 1004423674323501094) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153060609606910172) (lf 9002812830075578630164) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 963883583041880142) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 7084369478396991160372) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1004423676336767044) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 13288128548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 107764488110136) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1008892084880637976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241738821) (lf 860264503768612872) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242088) (lf 8560054936911655288840) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 8707854102468317904964) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 9297969746852769595420) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761481) (lf 1004403881905946644) (lf 1761481) (lf 1761481)) (node (lf 2023609) (lf 882782497342455820) (lf 2023609) (lf 2023609))) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 122607492366386) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056415) (lf 8117450179329202356244) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 864790090139303988) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1099000917913403462) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 1098999263142838308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 8117513249515194957880) (lf 2617368583)) (node (lf 58827831894059) (lf 927837185984806936) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 909832137216704520) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 7305793433487435923464) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 113262784528408) (lf 127556905664586) (lf 1140973575)) (node (lf 33538661834773) (lf 981870486714220572) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855771) (lf 105015306240036) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 111060070252556) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 98961684070435) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (node (lf 876611) (lf 1004410481391730744) (lf 876611) (lf 876611)) (node (lf 2105597) (lf 9003056024455457079316) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 7895909104260166680592) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 981883680853753908) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 15570821224) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 9002902911963730853926) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 13556596796) (lf 40133852274697)) (node (lf 1941645) (lf 927847081589604376) (lf 1941645) (lf 1941645)) (node (lf 133605361377491) (lf 122604942032908) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 8117513223126915891208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 8560280157574954451026) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241869853) (lf 122609640030244) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 9932406804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598996) (lf 1080966176089964602) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 1826876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 107756703416356) (lf 3383707) (lf 3383707))) (node (node (lf 1826967) (lf 6641611572038928285712) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 864793388674187322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194667) (lf 1062977068226936936) (lf 7584194667) (lf 7584194667)) (node (lf 3178813) (lf 120957688315946) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 101167015591986) (lf 286725)) (node (lf 2214830097) (lf 7084360451406527102992) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 9298059835337991585850) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 1099008066416705644) (lf 16175177963) (lf 16175177963))) (node (node (lf 9740205143287027277828) (lf 3482023) (lf 15570108476) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 113255335444504) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 1004403881369075724) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101521842143284) (lf 666609713080860684) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1224996691971784712) (lf 981891931620196380) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152768102578) (lf 105565196386356) (lf 134152768102578) (lf 134152768102578)) (node (lf 8389402717) (lf 134155384815652) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 7231871355800711905300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 981890282822516800) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 7600869301964008489006) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 134155384815676) (lf 7047258149) (lf 7047258149)) (node (lf 3522827) (lf 129749620326436) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1335435) (lf 3162443) (lf 9002956961756329164850) (lf 1335435)) (node (lf 303139) (lf 8855301925681393827856) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 1135017065582329928) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 8707529810309797806088) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3383707) (lf 8707773037675025088580) (lf 5033517067)) (node (lf 1974417) (lf 123155772080156) (lf 1974417) (lf 1974417)) (node (lf 12617996332616565440534) (lf 1044957718492545036) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023607) (lf 1098955282677268492) (lf 2023607) (lf 2023607))) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295900) (lf 1004410480452206634) (lf 138553499295900) (lf 138553499295900)) (node (lf 1007735) (lf 8117396136133673811988) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025429) (lf 119859854393428) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 9297978767246163886132) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1099000917779185732) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 990902974870536228) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 108863999754296) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 12482723864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315480589) (lf 122604673597448) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200706664) (lf 7305739390291907379208) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946296333) (lf 1008913528579162128) (lf 111063962566726) (lf 1946296333)) (node (lf 6863008549520194945170) (lf 8264979100320919928860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961290) (lf 909832138022010900) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16443580601) (lf 7453367388276404027404) (lf 16443580601) (lf 16443580601))) (node (node (lf 83418980840614172431630340) (lf 15033720928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 123158187999296) (lf 35737953542169) (lf 35737953542169)) (node (lf 17248821469) (lf 1004413779524010034) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 111060607123476) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 864770297587499024) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 7600959377255090946100) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 1004423676739420234) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3326245) (lf 7231925408891845099558) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 909834881834975292) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 98961684070424) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 945860934235734024) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 8707745983091911983112) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 123156241842200) (lf 9003074068540780544074) (lf 5301723143)) (node (lf 33538930286629) (lf 9298140883638609985564) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 14965768228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 120955675049996) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 837769597188259894) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 15033172052) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 12348809272) (lf 1876163) (lf 1876163)) (node (lf 2105569) (lf 828760191729549348) (lf 2105569) (lf 2105569))) (node (node (lf 1319067) (lf 100065222246416) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 8265123228703135580212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 15839518828) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162419) (lf 127554489745446) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 990889780730888242) (lf 548875)) (node (lf 4362346521) (lf 8043591143241168617488) (lf 4362346521) (lf 4362346521)) (node (lf 13490512069) (lf 9298167921729048674362) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 7305541231908302716936) (lf 16980517101) (lf 16980517101))) (node (node (lf 900799099506311300) (lf 3277173) (lf 1044950569250865212) (lf 900799099506311300)) (node (lf 16040452267) (lf 123151745450008) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045651) (lf 882810539720867852) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 9002677717688710758412) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 134152768102548) (lf 117659824472116) (lf 134152768102548) (lf 134152768102548)) (node (lf 6241820701) (lf 1004410480183771174) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 93468420816916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957988797898440714) (lf 927851487487967304) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 8855274920576303972398) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 13153894463) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 13153894436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3408207) (lf 882806686598266936) (lf 1089541)) (node (lf 1368227) (lf 783712100156669976) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1008926169741606996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 891787497707962376) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 107212047581200) (lf 127556503011396) (lf 11476770955)) (node (lf 63225878470707) (lf 6862999529118679597084) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650899) (lf 1099000914021089292) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 97865930522636) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 113262180548666) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 945860936517435434) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 9932603412) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 837768492375031860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 13288333382) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 14764703780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 8707773031077955321912) (lf 13221666949)) (node (lf 127005338427527) (lf 688152) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315628045) (lf 860288693024784392) (lf 7315628045) (lf 7315628045)) (node (lf 16175177961) (lf 882780298319200264) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246859) (lf 1335320) (lf 129755660517446) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 864776895999770652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 14966489108) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105529) (lf 8560172032700990390284) (lf 2105529) (lf 2105529))) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937314840) (lf 13422461000) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 876645) (lf 1044940128856637490) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 129752305074196) (lf 2105473) (lf 2105473))) (node (node (lf 8117288054694580748428) (lf 1080943082922508304) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5704851525) (lf 8265042163909842763828) (lf 5704851525) (lf 5704851525)) (node (lf 132506789404873) (lf 1099000918181838922) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260711) (lf 891803990382575654) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 1044942872669356092) (lf 13355901063)) (node (lf 12550758539) (lf 1135006070465789976) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1044940126038065160) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 111059801817096) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 10940022812) (lf 134154512400466) (lf 11745239183)) (node (lf 64325255864357) (lf 102266258800686) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321755) (lf 122608834625572) (lf 6510321755) (lf 6510321755)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 107214598209590) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 123159664394326) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 1098983324787834936) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 990889780730806308) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 113259361976336) (lf 1826977) (lf 1826977)) (node (lf 127007486189767) (lf 7084387493895012302902) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726059) (lf 990907379560972370) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 11408998442) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 9002893911361545863218) (lf 1204357)) (node (lf 6510092321) (lf 7084369458605781860368) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 981890277923520576) (lf 13490512009) (lf 13490512009)) (node (lf 7584211051) (lf 8707493781512778776584) (lf 7584211051) (lf 7584211051))) (node (node (lf 109960827576452) (lf 3449251) (lf 1062977062656868412) (lf 109960827576452)) (node (lf 131403384971431) (lf 100066027552796) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 909832137485139980) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 76969840771084) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 65424767508531) (lf 138550545711156) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890977949) (lf 11140849702) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 97866467393556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 981894683016511560) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696718364) (lf 8043645202929371578414) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443580645) (lf 945863686705791044) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 1062957271447273508) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 1044936275599523896) (lf 4630585349)) (node (lf 1315106070263537698) (lf 927827290380009496) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1053955576127045770) (lf 122606687084582) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 13087408144) (lf 8560235113882099269700) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 8043591149838238384156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 860280997248581652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896633) (lf 101164465455116) (lf 16577896633) (lf 16577896633))) (node (node (lf 1220629) (lf 1335380) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1098983323848310826) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 7305793440084505690132) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 1080987066810892384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 9297996781644673400884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 1044943978019749958) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 990907372917112868) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 127555697705016) (lf 1543577607)) (node (lf 1035927981061849222) (lf 16107044888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1004410478170505224) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 990866690986704904) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 109964249595928) (lf 9003074066341757288518) (lf 10537246853)) (node (lf 31339638579221) (lf 900805693018800156) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139035) (lf 1099000914557960212) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 7748524300655548481548) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966046916740) (lf 1080971124630487086) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953526453) (lf 138551887888456) (lf 12953526453) (lf 12953526453)) (node (lf 843843) (lf 105015708975160) (lf 843843) (lf 843843)) (node (lf 8657969249) (lf 9002956945263654748180) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489035404) (lf 6715317483540607893520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 109964384813188) (lf 8043708256622689763380) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241481) (lf 14765514844) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 7748515307749944885286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 990900775847247932) (lf 13745036271623)) (node (lf 1400973) (lf 927843783054671896) (lf 1400973) (lf 1400973)) (node (lf 102158438002440724053245970) (lf 860268902083624972) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 129757942218856) (lf 11745222791)) (node (lf 64325524299797) (lf 11677630510) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605909) (lf 778276) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 9003074034455920082956) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 131956025983066) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 122608834625596) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 12348489764) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 123154966773776) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 900819986669961270) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 8560172049193664806954) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 120958225186866) (lf 1204359)) (node (lf 12953329809) (lf 864770298930003984) (lf 12953329809) (lf 12953329809)) (node (lf 128106595131529) (lf 9298239982621621616704) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 7231790284410349322248) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885787659) (lf 3416479) (lf 7748524331441874059332) (lf 2885787659)) (node (lf 1974447) (lf 113260167282716) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 14966423564) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 945832893064970252) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 13087703092) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 113261912113206) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155868) (lf 1062972118746890278) (lf 123160135155868) (lf 123160135155868)) (node (lf 1139548161054703836) (lf 828743699323617300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 7379517383576880857140) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1044942878508122180) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 1044943972181000228) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 7748515317645549535288) (lf 2483200005)) (node (lf 1368103) (lf 1080949679992307736) (lf 1368103) (lf 1368103)) (node (lf 7315480645) (lf 1004379691844468744) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 97865662087176) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 900827137522073616) (lf 9003002007648207601732) (lf 1155085)) (node (lf 102816485367955) (lf 819740899725983772) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843401) (lf 122605479100436) (lf 1843401) (lf 1843401)) (node (lf 17248985321) (lf 9395732492) (lf 17248985321) (lf 17248985321))) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 113262583201856) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348640) (lf 882810542271004722) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056383) (lf 8560172037099036901396) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 702640708586242064) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 8043645206227906461748) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 13557555274) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 1062977062656868388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 9002956965054864048184) (lf 4765048839)) (node (lf 58827831861259) (lf 837768490630152216) (lf 58827831861259) (lf 58827831861259)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 7453367386077380771848) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 13086916632) (lf 129755928952906) (lf 3154255887)) (node (lf 64325524299827) (lf 1008892084881096732) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407790235) (lf 122607492284452) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 8117477196528920117260) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 98961684193332) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487963) (lf 131955220676686) (lf 33539064487963) (lf 33539064487963)) (node (lf 106994141370981130044981282) (lf 891817741928415288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 9003074038853966594068) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 8264843985735028801552) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1008905279020630068) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 15570108511) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 111061815083046) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9739988966106397196292) (lf 3342701) (lf 990902974870536252) (lf 9739988966106397196292)) (node (lf 15839084684) (lf 105558753935384) (lf 15839084684) (lf 15839084684)) (node (lf 120410953375891) (lf 1004393985764278284) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798452) (lf 9002956938666584981512) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 900827138327379996) (lf 9003002015344788996178) (lf 1187857)) (node (lf 134702591025331) (lf 131953073193006) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605853) (lf 120959097602084) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 945837291111481364) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428896601853558792) (lf 1135009371618508858) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 122609640030268) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 108856349261860) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 7084333429808762830864) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 7896071256936496496698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 1099005860212703295) (lf 7584194661) (lf 7584194661)) (node (lf 3244349) (lf 127554758180906) (lf 3244349) (lf 3244349)))))))
set_option maxRecDepth 524288 in
private def p34704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c011808ca41f4814904520d808e054c905c01f011948260328256a40f14d429b8482a40b16ec2db874c856b08b415a5203879604a424352018dca0dda8ffd1ff1dfe123478051ff893612547db43bb8ec60eea8fec3cb090d47ee2d2805b0b8e47e604191f790ee1e0e42b8782a3eb011c0495137845e16cc12947dfa26e1f7a8f9c0df051116a62d4865f0642157c124877910dd0de61d28378a3e30e9437283789de306540e94ee18b0a171a130c22b013e09822a1c54314a93b7e318862d0af93b46115809f04cd3b3676f8ed11d9a10fc7784ed19dbe3b8421e8ed0a3df102c2c283d09dc3110c76fcee11dbe112476350bd888a110485e51ed874a199c3358374a3d708ac05382669033215c40c479b90ae1e6a8f4c6530c9a1d328f3c81b0f3b200c3ce4e819cfa3a042498e64a3cb15ac2b686f0a3c7158c2b286f08efb16f43be51e1827e06da529c73f0e761ce4126833d03f20a62127c73f0e76093c14c44698a6603c423447dd87461db411183ba8f271db42a545438536290415189c1054a295c1d188d1119a14ac3ab821502c6150c3c98195034228b42798a528f2714ac15189c1042a0a9452b8757119a23441d1829b1482058c2a1879309d60de413b82790fb229642858a2d0436074a3ecc7630e391e4e37286ef14b213c45294163842a1d5c295861d0742037c1ad885910be229c44387b50fbe22943c9888523be0a2408281070c86191412d85a700b2027c01885e10b02099c3ee87d910ae22543bb886b0f9a00442af824902c61a6c0f2872d030a1b541bc51df8c3a0e8406f8286a3bb1d541d951db8a561d5c2a151d98c021712390c0d5019e1c84034802ca3af162401a9168a3ab08ac32e835d05661fa413151d38b1a1784115809f047a09948e8c7d50f79473e8d5875d0e9947361e385390a6e1002366c6bb0d9a1d328e5c299016a03ec21b47e791321f9a8e4c0f10229471e8e390b10b1e43ea8e3c5890b1642ca8e2c57d0d12184a8e1d0ad0b1e43d28e0c13309150c8e1cf83228f031e0440a517f873645fa8dfc3c700d603ec2004255845e01c41498254a37b0c9c3be51bb816210d28dcc197032610d28dbc805236b229c3ef51b383da07fc08a51b18a56150c0da91af90b61ebe44f87aea35b44dc41651ab8dc21b7c2be51a98be218d28d3c22f04a9469605884368efb08bc3be51a3a34242c48c890a2a3434684220843f1dd5468686f844d1db9467e2fa84370866009c373857ca33b39848cdce79087e39ba8ccc3a30775465e0f08104a32b1b8c28c871ca32706242655191888e10fc764513d8a7203ec89e518f816210e28c6c5190e3d462e73091899cf211347095187a30e42c42258eeaa30f11242278ec8a30b3b9c879844d2159460e406886190c621828c0c7690dbe1a2438c517f842e0eda1b4c6dd031a0da28bec3a50dda188c3a6517b8a6a0e94377874c87b3013c1ec41d78cea04cc16541d583aa079c0eb517985ca127c08c81488477161c11d51778b56017c1f45175816e15c42b7856b04ea06640165173847245c6040916f8f7e1e0644d8780a2db1b943a6516b8ebe1c5a37cc6f9093a1a1211bc227046d08f6113803b047945a6113916785ea08f243ec89510f9459617a91638df61a128b0c6b102de0ce28afc2270479457600e80150121456e0e58152a2b315e42b283dca2af19cc37782cca2ab125c08d8148a2a7164417c823ca2a3082c0f285410f6a229c42c514f829245363e1879991021e628a5c6b30d7e1d328a4c04d07b1056e210809482ab1b8c272409782b6005c0aa4095812e004c04a51478d721b2c3a651438792450a8a2c5b3065a01b412b4151a26205428a1c5f9017610da8a0c3c508360f6a89fc5530b8944c609281230401001e2d380070f93171c89887c8a27b18cc234510d8a7218cc23643d7878a0f5a390c1bf038a033c100812322191c7e38f872f0e41443611780d9005a06fc0e2910ca27701bc016511784660c0488b47d38a7211a23bcc7790fa544e63e8882190ae208289bc8a71105209e44c8826903b0f141ee47718ee2207289ac12702ad001e00380010b4e091a898c89910e120f61e291308fab22643ea47758eea20f2439c5a507cd1dce3b988728fd71dd43f5481f8ee6207a899c3c507b51f2e44d87caa263167c1ee512f824e0562896c8990f911fd63e488990fe91fa63f4912b912a1f62894c5a70b8d449e0948158a24b0424891c85f02db221c3c9416982d205b4016512182d6059c016511f8dc6065c272511d81be041a3bec07104ad0ed61cd83b48ef718743ab852d01be08542a1885910be1df43bd88510f2622142658105088e190a059c0b3051a09d288dc2fd024e0b2a88cc4491ce9445e093866b059544560f481f103a5444e0c9819708713dee7bd904f089a40ea7bdc4470882410a7b4c1eb03e6074a11cc22704713d9e7b38f691ef5443e887911305a60b9c7b65113a01a0b547c14f899d5a3a5c1718ec29ed33da47c482d52025444639b872f04de0de27b3cf6705d60b4c1738f729ed30b641778f689ef744447b3cf7b05be0bd47b34f7b9ef60b6c80451119eea40141719038a21f401c7bb82db206544360368200a21701341ee510980960562705ce0b221200c401a8e86a213382c70c803b1c11382e0198039007e382a883c2170765) (ReplayFast.packedGroup 6 0x4a06104927f8eb20ed293ec5170a9549ee3ca880ca4cf146c93352798eb60ed293bc8610fc549d60708458a4e705b4083527190de19128d7c1b9235e1502937c6e309cd49b6407888aa4d708842a55269a48e1512933c21d0a951e9e3d3880ca4cb109c1f090c6a4c7472c048526188e2132292fc541248f21844445243905a1e32910c2a301291ec60b687b0a41f1dd440b51fb8dae13228f9c4411f1d47be38391dd90da216a8ecd2592246041a8eac77710b1472e0308063040144968929258a38b079443451b1820a190c8cfc7971115464e313846aa30f163c92151858c4e19528bcc0e1020d45a63a9850b0a81459609986750599058e1d28162a2a716048ec472180961c828a8c59b2389447629591508ef713bc3bd45a9845216a2883c40923f542f6117920e9157082c8d848a985be4752453c3c92395229601a91728df3162437c489f8b22459244ed1872309226e1d29246913314b49104897888e42f244ac03723dd0f761e483dc911f0e848f947938a661e4a443c39b23b92216296919290e70efc4394881807e454a43dc59122d108ee113823a90c70f248cf4857808245e2158c22d056108d61138234876f0e6c1db428787420a1a131c22b04c5099e115826684cb08ac132442f878210ba42ac21322390f8e1df83e287d30efc1f44325873e0c92124c229049109161148244848f08a4123428987420a2215bc22d056d0ace11682b290230e6c88343b387360eca1d8c39b07610ebe1cd83ae88ef0f0c23b43e5877e0f921f3c3bf07cd0fae1df83ea88e70f0c239447b878611ea23ac3c308e9132e29684ca88b314c422c44c78a5a131a3c3c8110f0d02a640880a8901f204440747e590221f923d4c8110f511e5e408879683cb218c0f247b390c61eca415c863105520d643188349007218c42a479590c61e523d3c8630f4d1f1e40187c68f0b200c3c2401190ae00423c5c8570f1520fe42b883e90df221c4424833910e20ca3f0c8870fc1211644b88448fdb225c3f6484d912e2132412c897104921b644f889c90a7227c4294843913e210a414c89f1051219e45388668eef229c3bb4851914e2142424c8a7109120b6453882c8fdf229c3f7418f9102063a435c881111d200644088008ff322043fc47ff912a1ffa3c4c8950f111fde44d87f68f6f22643db476f91321dba41cc89910711cb6455872c90d322a43964867914a1cb22f3c87b0bcd157e436855e8f7721ac2af47b990d2157a3dbc8670abd1ed6437855e83cb1ee40f247ab8f6e07923c3c7bb03c91dde3da81e4831f1eac0c740a98f0e02a2008c77700211dbe3b78010a2cf089c2c49166a4bb013c40e44c98a5a1322254c52f0951129e29784a6895714bc255445b8a62116a23cc3c308f1150629585408a7b14ac29e453f8a5614fa91dc3c52475055629a8154a4b7085c918521f874a487a1edc3c507b50eee1d183baa41308bc904510b878a442a900c3a52401484e1e59212a37b16f48de5259842a476a8bfc75b22fd47ae2f291ea849f03dc12751b9879246e28ddc3c92375470633a91c0a31f0f248c752578b1a08f28abc23322ad0da61ce8368a34b0f248d25177877e45da8acc04d22b10f661e283d8a2930f148a451418b32450288fc519223d0a661d4829888db14e423652558792442a270c53509c10f561e283d488770f2421d4435879210d2219c3c90865446e119911a88cf14e423344658a721192235c53908d50cde1d3833686770e9c19d433d874e0cf2241c3cb09050dee1d2837a86eb0e941ba4373874a0dca12bc22f04ad094e117825284b308bc12c40b3846202ca163c233058d0b2e11982ca89170f2c245448587961212128c22f04a10ffe1e383fe896f14dc25b4335874e0cd219cc3a706710b3e11982ce859308cc16442cd84660b3213ac23104e910061e3840087fb0f1c1fe43f9878e0fe21fdc3c707f510de1e4843688730f2421c448987961222274c53509d1139629a84e489c714d427144e78a6a139a889c3c92225152e299854aa46f0f1c91b52078796481a0ebc23303ad45861d39160a28b08bc8a25253809e20f2928c17d249f21743d1c8970f4509562de8254a49b16f48d3524b8a06488a924c04107a11fc644b87f0a48f09a41b95245832a0732921c6831e1b0f4440c88909e0f3c1c7865241839a065c28e523f8f36224291ec5bb0b661b4a91dc59d07b948e6302860b0af905560cf8154a46f01c42de8400a46b08cc37286df059d03ce07b80f300590f461de83d0a46715bc01191a6a46314ac3ad8540a2230674888522f8eb6141409d921b235e489a916d21d0ca948ae59e8a4b068a2c72785c6e30a321c6a243c3cb090d3c1e7838f0b093e3f5a783c49709263c1a914c5052445489e104837f030e06da85ac4972169489624f8497216d488e10b9214a443063436e84710991487e3728374a3ff47fc7c88efb09223e4a2a2c52b0a890f6e02483daa43b1894311857ca43714ac10585050a81486606a81d4968b11c45a2521780ca43fe023808c9dc710fc2268ee2a17f3d6c85f849521fd479e1de8041028e479c1e844878cea121a7f5c193019e07327ecc75f0c1e1c62786cf0d1fd612547ec4df799ae37dc24a8da6a1233cd4848849520e1121e0998486a42b14ac3ad854123060ed21bbc3a506ed484e0948488a423)) (q (ReplayFast.packedGroup 6 0x742b58c67087213342248c6aa86310fc1de9431045a1ee440f940d074e0ea41288253275e014c00e856b18b2317421b840508ae21caa18d40d074e0ea42d185a504b2019462c542fa75e3162a16d3af18954b8e9d78c449b5b4b8ca068daca5c733d46c880351bc618e6226843f04721694204805b0f7a1f143df87710f061dcc43980830102171410680e10c724b8aa15c3a5075250a62fc80bb04e9504668a83a7075250442b08252a84f4d342e354258bc21edaa11c035006632c2a10c0171039507e2b58436a823504468a541d8b0e506e97a823aa83345bc11c54178f7a1f143b7879b01860522a0ac83f0f89504e33187b6a8230e9c1d4881d00260942a07c0110f8950361d383a90b7a01c412c540b874e0ea489b53d9807e0bb40bb93d8a81317b48c75407811e501600e80d887c716941f15403899a463aa00c4ad27ff019c1ff53fd86fe0e3460653fb8b3e442a9fcc7370e8a1b4a9fbc41b27eb16641ea53f3892e1a0a9f8c3a5074e4fbe0998675059d4fb62f68612a7d716648855141809e45029f4c7c310d619fa9f3c87d0c054f96001800504ce1fa415b53e3910619129f0c147247e1a0a9efc66b05912ede1bf8bb6a7bb178476847898f121f029edc1cb22112af633487150d2d2abe5588aaf07022af29ecc147229a08ea9ebc4090b4a016c1f44799807e1e629eac40527a7169477053d1895a480a9e7c4ad082a16c41ff53cd8252055a9e5c59f279310741ed4b9f874e0e8c531cb9f14c60d145dc53c78d064f1643587c2a777107c9dd4799828e1e643e1915ea787197434153c18d064efe44993bd8f8e457a9ddc59907b54ee63349212a76f290c1a28b06a76b0e9c9d9c3a306b14ec639b83a70e8a0e8c1ac86d2a75f0e9c1d493ad80ca09429d5c61d0c854ea61c58886a74f4e9c5dc838117554e9e1c2838b17f51fbe3f78804a74b1d64951c21325454e8e5598bd3070e2eaa962d2c5047119be339866ea7431b64383539f9e46416c17c8f768373031c10381b8a73b167c8a4539b8ed649aa97dc0e925f54d5e10a80e126ae15129ccc0350b220bbc9cbc08322de457a89dc201270244ea9cac0eb01da00b29c9d27b076d1e4e1118792a72313bc9c7c42721b54e3610a9324a71708542a247fb8fe21fea9c4c7c70f694e1e890802d05760ce29c2c16f096d4b2e10892caa70708440c050e383220732852cecd112e429422690e2a70304c40968200a6ff141c284850115c54df6107838b0eaa0d1c1d952d58eaa1b5c27d92d4a6f70e940ca8200a65f03e4313932ea6f306541bc531580fa4c529bbc63301f611aa9a8c16526a14dd60b88200a6e70b449aa8f66a6e3013c0ab5279842e49e29b7c6dd25354db60ca9200a6d7084c8ef8759236a20141db5369840e1d4406392e4a613219c9845197840e1e543d99196a6cf448c0825319832a4c629b2c26906f11fce0b2869f03ca1fcc191530ba61604129b1c21525834b0408351d58a5605848ea8544a6c30164124535f80fa06029aec6d70e0d4d6e39c86ab0d62480c2725359808e023a9abc459106720cc42f4369855a0da29aac127058d47be3a991eea6a70f2c1e484e2a6a31a7c19152cfa59e20c29a7c787106d13260c484c8a69b1dcc3dc534b83aa3da40e9934b02294b6e10e92daa697011c0449316a693011c0ab5347809a48ea9a2c6ed04e20de297cc3a525f14d0e02391cb00594d06023933fa396023299ed1dd0a814cee02483d6a6731e8c40483b6a66f183c32a5335808e4cce8988156a663065c28b81d2a5c74b8c22c532f87e211aa996c85310b54cae40184caa6530ed40dc93278f662032992c0e102094c8e31b82a8a6434b141e852e58c024b92933c76124cd4c7e212913ca63b031c75f531b80ea108a98cc26923e14c5e0c8819300594c560af8180a627065c0e953119e160744987c66924054c36100833105314c2e0b687aa905f214c41753099106190a983c19523e14c162a2924f03051dee0c686dd0ef54c0e39887390e394c063aa838125454bfe30791948d531aa43a652fd884e4bee3108458a5f31ba41bb866f8cde1d3297bc621050d4bd62e392f38ee61efa978c65d0f6d4bbe40688610a894bb6033808ea5d717dc13a52e98dda0de2973c6e30a2a1c72972c0df0c3a46c2947c38d251d4b8e9218104a5570e1c95552e181be041296fc74105314ade1c692b6a5bb096c8ef52db8ed6152a96cc59f22654b5e3aa92d5876a4b4e38392d190da201a967c84d09554b3603e8106a4d349a432152cb8a8a493c0c052c9809a0f5a950c75925414b1e0f092a2a58b1f1c40d52c380fa0424960d1230a894afe36e842709954af61d987a703014aee890833aa57303a422d52b78412142c90a52b58dde13a2192c23f06494ace306857ca563034c066802ca55f149c27352ad8d3e059425552ab830e142c105885b0f5e031c0dc52758c3649d2954c0e108b6102432252a781be4a8a952c04b01b14a8e1da927b02094a86940929fa4da190a94ec1b90f631ec4082529b831a132a94cc5b3252f01948d351efa3de15028cbd19703714a563148654a52716cc8d352918b3a0f52947c75507694a360cb84e6a517186c22c5289892e42aa943c5bd07fd4a160f981148e4b068437784e687db0fb42334647827606da320c6470e4a1902941c20b0a81) (q (ReplayFast.packedGroup 6 0xbe49f88ca1015208a46b94c73a7e202a41148ccb18e637c46cb93f11be2125408d8043074a0e9c700866b1aa20b3c6b58d9f002e007c8af87c50f3620640a383d102ee100c0478c6e98e7357c63982f31b3e35446c24c73a7e236dc6588043074a0e9c8af87c50f3620640a3814907a206942018da91b5a0b3c3358c7302ee1b446b74d5fa7e20be424f80a9045222043e1886b1abd36de24a86c51be936b602294069b53005c01280d89b3f0e941d382d105da0b243358d6e9b37100c04a4d89871a2caa633c27b199602a46cd80ff18aa010c69582ed22be1f143e1878310d636246cf8c670152010c07f82ed22be1f143c18d891b5132c608b8cb09b53043c63786c518e5319e9f8849f021e353c6334d9f80860bb48af87c310d64fc46528ca1092a1b146a78cac9b37315413d8d2b1996359402193f11aa21b446f88e0105f2366a6cbc2f91ae7356c4404d51874a0e9c33582ff0591315613d8d2b27e20aac6cf8c8f1b2e330401f8d731aa231546cdd15f1ab7196c24b93c698ab03fc1558d73007e02a46dd8da505fe356c8af87c50f0636240878c549b1301640bb807e9ae70b4417c8dba9aa309f46d08d73007e4fc46cb82ab074a0e9c8af87c50f861e6c43586831b76369433582ff059e356c00b8025003e35440d280d89aeb09dc6924d51823605040bb8c550842023a341c4970cb6458a13dd3f1074a0e9c88b827b024e4d5432b82d10d06323c6cb82370f8621ac6b9804b1b4a09f46d0889f091e456c6cd4683874e0e949aa82d100864efc1d383a526aa0b4413d8657222e4fc46a893f1074e445c0938d75074a4d54168827b0ae6195c39f81f50d0636242728dfb231e10f46e64d898096456a6bac04b1aea012c249849922b637ba6bacdf5091a456c6fd4d2ba7e20e941d38d91008634ac88b827b26aa195c168823b0f8621ac6ba4d51994235446564d759ba237a46a8c4930d0534ae6658d9100864fc46a8823b0f8621ac695849f1abf37446a7c65b0d0534ae64d8d4f04ee34aa6a7c04304764fc46e887c510321e6c1de80a90b4e0e941d3811b092a052444a81a51a9e0b3c00b802501b2043c6304d4f8cae19ac6a74d519b22010c05485a727e20e941d383a905a20be416382c9022e009432b85730cd609d46568d371bea125411c8d4f877a02a411487bd10721edc23c85e10bca130c70294091b9934ce022810f011d34a61d283a90bde36b268ac3a907460aa2682c40918b934061ae93e499ff33fc01b8031191d33fe62a803d187933ee640942b192d33c62d285c499db0ea41d191b30551310601f9423188133a633491fc81533454a0580a899b715cc13a4cb182360e941d393f1059e19ac6fa4c7185de457a3c0c03707a21e0404040a9a82202a431cc6390b0e161467446399b3e164c68040a9a822345463880a90c724ebca068db71b3e31bc203805b00860e9c1d4825104a6354400e856b0b46353c1d283a904ea34cc8af8d810f7a0d743ea877123d60f9c6e48457086d18e668a9411015231c431c4c598ad6184a31ccd15281a0e9c1d493af04a6168c62c8d15275e5044a068d8918aa102431c4c598086457c6a187bf18b21dcc622c40b1dc12e7e187827b060d1b6e3b985c28c733454a0694111b1216942f3d2f5046d0fa63e3823686bf04843b7427b874a0e9c12fc127059d02a631c827b19d231c4a068ced1a020e9c1d480a9275e311412882531aa2004c00e801f0ad615b466e83a5075209d466d822d00b610142d283bd04be204c3b883e707d2115c252843723fa33c467d85e52825097e1de889504be1b24682425f8932124c24f8cff19f632c42448153099a072c678844118f502a6a068ced1a0217ec39b874519c21b4c34592e3080a16941de803700b6441c9ea817710e221dc65887710fce1e0c18083e707d2020466e8ce501c21294116920319f6198c09087b7056e1dbc30f825f085a1b6c1af80c10152179a13dd3b10d9209ec638940d275e33b46748d01080a33842118b9e98d74edc581427b84f64ec262ec05b01052ea601f8177272d09ee33c863918e231ac62e942d04f634a43648d6b175209e46994ba997523602694c043286509ee33c8c5d18e2503413d8d290d9250346af8d7517530e941d383a306ba2ea45cd834514bd09ee13d942b192611046d4542da81a50dca16942ea86f4ebc637542d9a8631aea068d891b3e31ac2d28035285950ce2d2942d8812506a638c2d1285a31c46748d3f05b635ca638c2d1276231c4168942d19ba50cc3648ce0a8670b4c6724c7185a250cc62e82db05aa31c49d854358026007c0ab4c718d92355a62ed42d281a31c46a7804318ba08e2a19c2d10cf24ec2a18d2f30b8535461d283a7075235441284d438086457c62ec7bf0ee64f5231cc3a5074e0ea462e8ddd0c72350c6a8c01f059e15b41294d43874e0ea41284639a81a0e9c1d48d3f1a8633746a882510086019431c8c4ca85b0e941d383a905920b1c2b6801f04b136ee1d283a71b4a4f7c69f4c71874a0e9c6a193df1b75317662e8d9f1bfa31c42268ca498e331c421f8dc89b5b02bc13a4c71a81a1d240ff83a70752094c2b5846b234931766d68c5d18d74ebc62a4c5d98ba4ebc6384c5d887e3174a158c6b0bc250b2635c43f18ba50c43318c6a98bb4ebc62e4c6b874e0ea41288253275e) (ReplayFast.packedGroup 6 0x12440178013013a05cc0a081ad211505ce2b08177014314d487a8de921a2416c26983ff08ba12cc367874c813b04f409f807f0012032204dc5630ac244147e08ef51d06328400992570f8620043e2879b0f7a20e48968227023600bc00a83c313223fb402c809d0ede027c050809b2006439421c84c302e60a0412385550b5611ec86a84a507fd05ce7018dff005e005413a835b213206b41c88141072a083c0b981770dee079440683b69323004c8d382810516474c801409d8786047c04e876e828f3d3c7a8857f028e3bf2439c51d032e149a41fc51d0a4e1ed60cb84e8828f196c0a344798d4a13020a3c2390f8621ac79782f50df619fa061c02f002a004c64980c3028e3a2c7a785630afe158477e8f5108f2111c7a344798cb608e43de88390ee210e421b84c308ae11e4239800b094a0ffc4398f4288ef0b8c78b41479c4e38647148e090cb6051c92b87c310d6227c70e414785ea3872061c57f005e005c00a80131976030c6408e308187196c2b2857f0ac2051c23b80c305f24f02061c65b023615fc2b083c31eda08b417287b50f3620fc8aa8cd300b6030c00848918b4a102402d83e68f6b22446a7477985ee1a0c0d688910f36455223bc5610afe32dc32d811b0aca158c1e18cc705a20bdc17882cb0ef2208c420887908ee11e425284c307fe10e469285a50812016c1f385c51322109c3da85fd1f5134967d084471f351de618887791a463d841938f7499a711dc25283ff1f39331e2b0857f196e196c08d8cc7111a224441c879b08ee455425281ad169e0ffc2048f7e998f15fc6a74cb782360f0c11382f9196d051e32d8cc719a64f046698ea5028e3492697c32704ad349644986831d2d051e752865b19a6046c3ce877922aa051c0d281771d2a34941678e970d0606c44468ea1107211dc23c84a50986130429285471a531b9438c4d2586220c9c7488d238b4e4d82669c2f905ee3a5a663ccc705ca0be47494cc78cb6046c5a78409198e11dc25283ff1da9331e42087c704763a7265dccbb1dd933062d284090b8d32ee08d857f005e0f0c65d8fc319820bcc84d4cc19f86089c7428cb7996e457a65dce7b0aca158c2bf85611f6a046c0178017002a004c1e1822704724f643de87c510721e0c65b82d105c20bcc65d805900b633041ff84a508ea130c21c8447198d3306824901b19823f72663d051203a3f84660c327059532ee41c912d0ee200bc00b801500260f0c3b780a119760b2c1888cc1081241ec1ff84a508ee11d42aa84c3049210e47f0832720a13306060808099770054009901d087210dc261845708ea12941ff901b10e710244394cb78f8a1e6c0a3941700f62d3a649cf4d192643e2650c2f32131324e2bf8fb11903196c11382f9278e220263bc7390e621a5634a8718987302e405d8378974f1ac49c247ffa2be0e543ff87c0973b00ec01a8e0c973709bc0ce83728deb048416d82b70dea457a2f7cc830bde0b4416a93b519092af62c98043047117be64486c90086164c8af87bd0faa1f9c55e8c8119f644b40548c85062617bc15a85550cae198c1248ca100be4f4464945ef846202a40058121049232842d185a7079619a465285970afa10fc2f78ca8957b02a41ae8abd06261b246424b81899a484a55ec2b30562156c0068266955b164c501c04322bd1bd63f387bc8cbf1ddc402439984124ca208ec11d1af10abe38a82418b361a5a08eccf504f607b40fa811d191e320c63b81cd0086164c16d915f0f7a1f143e3879b17020902121c43f1951090608c83bd01522ab41898c850732090c1ae82411901090e1d28b04848302a411483a507520e8c157837f1706090c12087b50ede177404c82748733215c3648cac823b33d413d8a03023a09ec69f82db074a09dc6af8d24823b330401f8d3f05b630e4182827d1b4216348af87bd0f8a1f0c3e087d50fce1e6c43e8d7510020cfc08c80a907320d742f08b9b056e0ac413182670dee1bd432f831f050a0a0c0528869157a0794102811c97370464054839906ba17841318267056e0e4c1ca82b10c060a1414180a50cbe19843ac81ab063e4712501ca0317030c14364830c831f003415b411d86ba20041c8820f0eaa0edc406880503ca219c08e80a50dae063a55ec2d1074a0e8c6c4814094070e945018abd19760b6c5d7835d196d2af62c98043074a07b40fa83a305e62ebc5de837f0702457c55a8be30f8a074406a851b0f3620645068bdf02960f44109875b2585280e6a48593008602a41d281ed03ea0e9c1d483a305b635bc65b8119092a127c24d8abd06262e045cd8b9d155a457c1bf8381075a07443e28ba70f36035428d814114062e940bb80df26c52af655e8cc7087e334a55ecd291a6e34bc698859b1579334e70286c91ad9331e663942b1b9a1b246b14cc79a6e1b246914cb7996e50ac6948cc7087e334a6b7c2db074a357e1ae8b049aa3203c1db4d2b899a36a42444aad874a0e9c1d18b9b173a0dfc5564ccb81be32c6109930098e70e1c5fe427b84f633d2633c27d0e3130f60bb8c3c98ab44b41234c3d8816479a13dc27b0c72164c2c886c51b4909ee9f883a5074e34ac13d8c550086319c6398ca118ee046c24a8cb1195a19ac6a882cf190a367c00b801f22be1f143cd8819028e0f440bb8403011e30f2658cc5504f634ac6338c7318ee)))) (q (q (ReplayFast.packedGroup 6 0x72c04b434f8396147a18acd45246e342206ec5a70b4a342c2a685330a6e03746fa83151a260d3c29484c1220a046c24a8c3c8a5314dc29c8d1b246e36ca1a7cc79199d0c5606e8df50b4a37346d98c79196a0d3c18a854d0a6614dc2e085291b16197c3e28819203a0f4232fc3150a9a457c66c45298e6a1d0c9e586d2869f16942d38495092e362c9e58dbc862b00fc66c40dd8b4e169468585a303fa1d0c19c8c79196a0c5468880dd0066482462d40dd81ba336218ac5a70a9a168c29b85350a7248dc1fc91cd1b9a34246248403081e007c08c81771b16479c24a84851a35037663c8cb50b4e1694685854d0b4614dc29c915f0f8a1e0c06e92371b9a31240bb90e481bb169c2d28d0b0a9a457c3df87730f861fe43e287830f361ef43f38c79196a07f43a183390aaa14cc29b85291876351408c82b7056a0c548928d1302ee050426081870806172c1a7808717521d641bf820901ba197c1da51258b4e169468885a32411439629b853907f2473420180530105344e29b853918b648dc6244c798b4e16942e0813719b232e463f85330a6e4394260840318f233be67785a51a2644166c5840f1b61344e29a8539087e46ec68950e58b82358639a87430da534366bb85370a7248dc6864d0b8a6e14e46b092371a1531fe29b853918fd438617e9134a1370bf4093804b02ad336629b853919b1426696283d09c37043c0464d1d9a3a0b541738d3c9a3b356416d8d3a98f3333c63c92531b2931e665c8de10a6a31e4a0480430b0e457c3df87730b8e344c70d843d1a39414602c9396a093494c6674db9864e0b22215c5350a7210ac2148bd69b4b14d429c91ba9aa708548924d3584561604a124cc5868e05f43d383b2997333146b78cc51a6a32e2681c031220d32e66818cc51bc2369465c8db919aa33bc6a98da11be533be29b85390b4e16946774d538a6a14e411385872092354c2ee8432a09300ec2c38e078f7a08e26a9c3c30faa1edc76886630cb60d6c6a98ef51c0d380e02c88a49b73331469ac44d01ce365265cccc51c06369465c8e031a6a380c29a85390866158c92e844d1a4d36966b78cc5998a379c2238dc29a3f011c905815699e7169c02c824699df36e491b8d1e99a30cec1654cc5998a33446798e0919dd33ce6d085330a6a36947048cf31b9e11046d34cf399e637842c38227209238246c68d991b1635041e0866305c608f43de87b70bca09e469350499c1237846fa8fe104f233bc113858720061ef46798d8d1b4e36646c58d270782196c2f287b6a03b100c260500380763fb62c3823899e711046e14cef99d611046794cd98b4e169466c923719dd3f863358301055d3f7633582ae9f43085c3ad83b72306496a6bac53303de07dc29a8d7499a333446624d9d842a47ba668c1ef03ee02fc0e685330a6a147a662cd9d19a132d629b85390b4e169465a9237198936ae2998537098136766ce84451b85344e29b85390b4e169468992371b553e6e9a784589b9b14dc29c8dcc9eff03849b14d8b8a6e14e42d385a51a1e48dc6c54df9808e371e03280929b7b14dc29c8d21246e36f26dac127059936766e38db51c1236726dac4471bf1347629b85390b4e169468e92371b6936762208d9c9ec3491c3214cd199a21114664423d8b0e08f277ac66b024e0c041664ee1a7f614cc0f781f70a6a494c6ba4ea196820d145904e9590ca14fa749c05f0b560f9a748c65b1be2455270ec04d24763872742c16104221d4c715d2510a81389e03391cc9c3b1cf439a85330a6a1c6428e4e1b8a6614d46d244c5817e07bc0fb8535026e06bc0e784c509222b72704c59d24b938162b9848a9c0714d429c8e01817617e421d4dff8cd60b326fdd3fb0e31039e29a8539086a10cc00a85631039039607280e70edd1c0e96887029beb14dc29a8c949be348fc3424def81d24bda6e6c4171a6d37261058dbb9b0a15026dbc7590c36084c6cfcd3f076d365e3ab92591b0b491c3224d3fa4e2202a698d419010d329e1798a0298f3329c69f85851b0a31e40208d971a6136166c28d9f0a6607bc0fb8535012e074c6d2c7150a39367e6d08ca3194e34fc2c28caf1b3e124c6984da18a6e14d46b94d859b0a367e0218c7c9a630f4469888149b0b0b446c28ca69b2f127c24a8caf1946362633492069b0b161463e915f0f7e34c63b98d309aeb073428f4d738252121264ac3cb238131fe64a923718fd35be29a85391abf17b42194d3f8a6e14e4201840b080a30fc64a8d3780ce0fea698c5850a6e14e49ea8c95246e31fc2d385c70806102c1fd8067187d349628980c7040e1d441c692c7265113c657184f115b9334e37781a106f1331e038928699771d7c8b64cb7a70247f2650c1e72509324e02f82469903320417182e51c31320670d82f91c5526462d883fc91031d0432a478b85ee06b48aa44b38dc613821e9c2f3035a0e468a7915e82e717b421b4147844e2202061c5f908710276979823881370134024804f005e167c2ce83d30b32030c0a384971cf600bc0a3809b0139028614591a6813b125c776409b805e051c24b8fb5005e051c24b90fb005e051c24b809b013a111c870409d805e15fc11c87c50f161e0c3cd87bd0ee2125c24885630ac200540098439086e115c448809d02e6046c063814105da028204ec563002a10dc21c811b092e) (ReplayFast.packedGroup 6 0x439a8adc4071f3945560198e2ca29f0fe466c5149827244969288544a23f0f842555107827a05f2882c1270595204692d91831021439e3ad92ef102143968fb80809f4f3e9c7c984431f193e9e21f84491f4d264620c8067132143160ca83768c7b217c437863ca17b0a5c31a4ef7a18a439c2208ef6a0ff08640e6506782c24b2a824c06707f93c6e32e8119056d3a4608c83909a5f15942b083271a5e007c1674721845e1c823cec7550f39397624b8e908deb198c37a4cb79b1232da3f9c52f0fe5389e10893049c3b08448ea45ef84f617ba278c4ed09e114a624885288d070bdc34147798b121de26a1c5851a852ea61768ba89bef083498a4dcf84264a9a677d3af2179229e1d488a6991f16b46774c87991e321a61bc215186d36f601d8238902b00fc40a41498b0a052265dc3a5197536ce18193b48f1700e43c54d8d81d24bf26c5c18d257d35fe10992e09aef085490a4b9d80862e726aec21d24f93516104928e9a4f08749984895877a2252408c75b10213486078919292ff14d488f49118b4a169c7ed48fb9a4223ec4bf837f122123ee1c0838d11f534864bc898d070e23f2215c4970855346e26684389a3313b492d4d1384324d2a688c067082e47d2501c585140516be2d685af0e9902862d980a09a1f16648a44d0d84d2334a685c51725b520ce2a0883308b534260cb84e499fb01bc1fd4cef8bd216542be4ceb80d6080266cccd919d6323c20490ae99d7321c7304cd999b2321c72e4cd9991e427265ac4051f39329e868840521f111de23b82e105f2409223bc4771ea1328e651902d05f23c6a651c2e305c23d72647c40b080e4332643ce77080a39aa2f7c5ef191d31fe33782cc98f314e4078820098db083c0be48e3845e0f1c2de91aa91c32384471857c98bf317c224843f20fd317e836844320cd29fe62f8c6d177a04e453f4c6d827e04ec5304c5f946a2ac409e8ace98b711c427c8f5298930df41bf8ab88bf317e405d8519087130f630d80e1101a202c3ca883510de4aa40834c3b8c5615f261bc0df26ce4962547c0e10c36116a546c0b909aa10e2450c7330e761c5a40cc4ef24b11e7627d86d726ba4b5445081d926551e1610d919889e32264996853e898b12142b29420885700fc17c8e908723197415a4149880a49220a1c03f072103960a48d9501ca13142049049085633e40a186c91ad113162cf93cb0b82131465c910b187d13166c493cb18d2167c40e804d187e3b840738c6d098a317a1e9c4f115bd05261e988190f0a2a3407284050b0a10ac020811b07a2206c3ce87c7102a339c63e82e902912a362e08a879972327a1e9c6c919c617043c28c87197200e42c2842b1032046c1e98d58829306b40a448198f0a039420285851b1217046518cb9007210ac1e8881b0f8e170465c85851b1233f46538d7e902b0bb48af478581ca0f3468c83df0b8236ac06e84228abf157c66f82f31a79157e17082dd19cd037602280dc885b4fec70e442b8f0a2054215842d05e60bb42af86c91ab9157e6c484951afd10b640a858701ca350c3c28d948857205401f8587044e1e1407283bf00ae14dc29a85390856343c6d382f9092e36641e591c1090a481c6a08117004a007c2b686570ae610ec6c6842d18ae482418891a7056a1fac2af828b0bca349a215c8150b0e089c3c2813701ca0efc02b85370a6a14e424f8df71a420f2c8e08485240e355408b8025003e15b432b857305c210ec6e7842b056a0c4412b442d8b0e089c1df805b22be1ef43b8876f0f6e10b4448442b8fd6157c186842a902b1e1440a8ceb093e341a40ac8151b1233f240ac785092a33aa409c42309811e163c28565240e167c6ea84971bd91e169e480e50a6e14d43c2910b102650842424813902631a424b8ee118e9204e09b8e0b19f210242c391070b0e015c09e941a8f0b1e146ed84911ba91e166c48ddb093a37b22acc8910aaf20843e2452985ee316a18ac0351fd9050e2c382ed27b2002c5d440e59b6214e429b92371a3103760328e1a80af168c2d385a501ba015c6898e2719b20c540a180e4862b168c2d385a500ae344c7138c791c4e30f20a1c2db1aed015e06e85a50b4e015c6de8cd905ea3432072c5370a720c5202bc6c90b4a169c06e81fd0a6e1d0c29c8d0b187636f402b8ccf19b20b5462492370676445c68440578b4a169c68581770b4a169c61d8dbd1032362c2058037186e15342ab85590a6614d429c8d890a52125408d83d1151e2a1c546881310362054072879d0f0a1dcc0a180830b96062427980570eae447240cc5a50b4e168c65a881918f3342c624c0dd0b4a33641738d76987703741778cd8903303742d285a719b21b246de82f51af903762d285a70b46170440c8d8b196a344461d8d1301ba32e463f934719de36aa61dc41d0092371a06ec5a50b4e30ec6de85a31032362c65a8d1101ba15342aa85370a6a00cc66c915f0f7a1f0c3f3886b18924fcc2948c79090932d629b8539081e0fe262dc1b10dfa3a4261dc6c901b920662d285a718b630ec24f8495103236f261dc0dd0b4a169c61d86c91b7931e600f825698930c441938d4502320ad261dcc5b0082312466c4c378a6e14e461d9237186d316e2d285a701ba333c66c8da10d92010c2948dbd092631262a68555278130f668880651a5d20666c485288cbf)) (q (ReplayFast.packedGroup 6 0x53568228497207d38a6a6a8e1f1c46124c71454d5a9aa127c24a8e7ea9ab39a424b8e62a9a712547dc54d18096516aa67c65b0d0953367c88efb092e3e62a65cb3d16aa4a8454e54c98b5a531e2ca85daa98b2ce41bf8aa8a94f0dfca5354c3968e2a9c1bf8b369b771d5c6dd54c196f6488c5a454bf8c56463c56954bda07a39242059056a977295c5b4941b15514d8e9b18e3aa9733954843840b20d152de02c9170a96b01642c69171806a45c48af51a988ba46a2a25c233289552ce020849f230d52c632d867ea8f319d4a3c54af8f1208d2a56c03f1c3d52262c6915e9fb7016c02c8fda946b522451a54ab8e761ccc38e54a98eae361269fc7591a7e4a02a53c1870731529628f871ca81b0534a064bb58eae08449344a35946a2ed2a51d3810909239e10788e68d2b1d243a38694a9433d4c2498f3c9c571cec3a08e2aa93f1d641db549d8eb2190aa4dd2d1248f491c32052efa5de45faa4cc12702a53b662038ed8a92f1d5c9345495842e1d6c2a2918324f118fe3ac863ea9271ccc3a094918d221b4aa47c7590c7e5236936927ea91707a40fc8114a91328d4107820914794abe1349378a35f20a442d50a783364aba852c44120953b3610a91ae912f3b348528897089e112c85351af818e14248d75487a2ca2e9a02fc05f0491191e2888646a90b18049d04ad587060e1456a4b9981c2037c5cc5483808a0362a40c51309fa143c618547f85e63d42a3ec5e90c253c7e78f900505c23dd2a3dc6110af91c064368700a897519401641838e76512c3078183243951e609984888e2f145438b5477a16643442038e7aa8870ae4a218376a8eb011404754738e761ccc38c54718032009c06c540580265012a37c385158551b60a681cca8d70e0c5fd533d8a164cf2a34c2b91735519e34682bd060d51963a4874702563deaa31c26f017951862b885770c69300e1e38c02a04b409416d8fb4a8bf3e0ca2ed00d05c6422aa2dc12902a551661c08ac2a8af16d42004c0387925064569c0f108cd2aee55d8bc318060e0c569545581da01caa29c05b114928d610b820b042228d2a28c5f304e9513e2da83f895931584564500985ba402281cd0391e3e0b94802544d9e9e10fc79c544b8d1a3f62565c37d07120e2c5654bb5950608145684ac98ac618d255dcac915760dfc5da4ac987120df456454198ade5062a24c5f1086d26064c088ff0712256a056c0ad01560802a23c06b07f9511692392d0a4030ae4900944383e20ce2a20c02502a544762798189223950fe54a941182762c32862c2c1218938ae346867690631414a0848258ea638aa206c3e102c24ae441887a3104a21340bd840d092a129aa1ec5ad0bb550ee09393da88fb11f433b543999a6147aa1bc56d0ae618d2a19c139071249261029249076550be09d820f071a14444439249901220343d187b3249150b619c833702d6469aa12c7530272142ca0854238aae4f5aa10c15f24a1506e09d83cf1e7150662ba8634a3c3061c1c191e09c57084409e85031c55505e15c8376a82708bc1198336a82308142a0885d10b61e8c3d79249a49205f2a06c7490e8e07040a793950401502601a9171062930ee3178c3aa80f38c40bb8efca7cf493c0bd53e58e921d1c8988152a7ab02fc0da514982be08441a19148a793012c0a953c784660f2c33a857ca4a3084409d925124353e7e7cf84071f294b3e07e8200a4cb47f4274482f9b1620bc6c64b97827a2a825cac13d172708440af939682cb03a40b292ce97232e4c5c88b9524ca2e5a7afc67d1ebd4cf699e93a0a59f0f8434f92ce8f4314341e7813d0cfa1e840be53bfa0ae411c202903c8287046c0a147a18946210c3d041bb827606ea9dbc51925194ec6012801f01f94e5e928853ea70b0ae48b053639ffe102c7fa535d82de0cf29a7c16509514d2e9a7934b15754d3e09c813b17c14d2e09e8ae0a0cf1ccc3a083570da53dc61aa86d29e07084410689f69947328c7818f711f8111de23b8fb51dfa0b947b64e358eae419a0ecc1d91c694cc67098ee908163b227b8c2e505f23dc2995c7530a061502967d2cf08b54ca623884a8996b32d47d853158a160e3440852bf84224afa7fccff9080a3fd2653cca7216532d665a8f8ea60b0ae49005301827631b297ec4e709c2066c8fe52f78f4e31b2971c7570a894b860af817ca5a31d5c29e4f0399463c0a7c5c40b08123e2a963ce311f1e102c7d852c58b4a5072961d13102e14afe3ab863d0a8934c601a8d309ef704bc1004eb59ef63aec759843f1d694af60d0819909114aa601a83150812016c8b852a782de0cea62acc550f794a3e00f808ea50f00d401d8e16a50b39e487b8409219d49f69f387c0992716ac6495271a07a39242039046a3a708241c688869903214c4034695a70212220edc6d123a507666408e2905c239020dec421012506ee0dd81d90379060e39d87330d2905fe0c181db02fd49260ef81b6a47f01b412b521594ae2d241a28b26a3ef083c95e4fbb80c612da7d4cb09149604e454e4fa79f4e3ea47cb843d1f75470603891a6a2b701b48e04e35990238d2741ce3122b63e3a5fcc16102be2fe2736ce6d1d06101473451e780de12d41ff50e796f6439c5a44c5b8272316a8eac015003a024a8e9c6c90b4147360328063067947061968256a2db111c22c5163842e) (q (ReplayFast.packedGroup 6 0xa40a95441802a5102ab1c75f0e31558625684cd1a3615cc241555f853a4702aaec04d01620362aadc5ed0af95566325874ca803105ca0045e5807621ea217c5310a5a029c2f2842eaaaf18dc2e1555588064b22aa9c7650ca9554600f8152aa9f107404a544788be511a209c41307ad553617e8096aa97005404645578aae0f8aaa4c2f90475551e0258da902a511ce296852f0cb611caaa2c10f1b59550e70a8152aa83007c8fe43e38a6214bc1f1520fa41e11d6296852f023611d2a9fc12900590ad633182b4a2e700d406c80ff22e554f63e38314aa771bec2c48602876303a41d855398a2a1e4aa9bc6890d1e30eaa9ac3a70d4e1d32959c6072565030e05d80c29c5f01c47174ff78ba617342be4ff38d4a1b4a7cfc76b0c4e152c0f5846a9f1754d417c82e31e2938de7f98ff7081238da716ce2d1f163e7a719c9e500fa290a717c5bd07f938b67198e2d080a38baa9acefb05ca3daaa99c66f05914f062c893c0aa6319c4336874c9f23123c7c84fb789263edaa97c5b304ad199633386650e9954b62ec8654aa5705340a780f2aa531ebc40383aea5df085c97755278d461a842be4df784260d1499c8df6a8f71824a3d55258ed20d5c3c252398eca48e435086890da54e4e30d8642a6bf084c9c981069be308349af47a78f4e527a043c5d1010d12063ab938a810f175c8d54085890213a2000c0870002021242bc58f10ae19746f855238b3244caa90c5ed0875547e1fc944f2a3b16e43a652fba74e4bea880c48d09324402a8dc22f05314b7e96f833caa3301ac1fd5517870a0e2c5fe551584260ed297dcc1306fa301a3efc61d0c861f7c14443b18c424bec1d88288aa274e4c082514d807e457c8a68140aa2342ec24890b6aa1f19a42414c039806430aa86c1eb03e6035483f946d029e4e52a85c04f07ad54262fa84328bab1cec39786548b9f173c2ea91aaaa0f174c2e691aaa53f37bc97d83b1906a1f8a072c0e51bc1052e3ac929f076105162c9849502361e62002c14b000a0512a82cbe1177a28346db8bd4aa0716c420c85da8d9b17ac3665501844e0164a07d40f046937263ab8dc8a9ff0e0454c54fd90e641fc29354df878e53f2a68cb2d153a0dfc59e54c995362d2c1c38b2a852f0a5ca254c1f8eae1d4c60f54a9893e4c82215c59108551a0e2c486828ef300e43bc537584de4dd285ec5f32179524e2c994dea8c3072ca6852b98c424ae211dc03504754ede2c68dbca18b1ba4862530d8dc64eda953c6b1254d47062de91c0a2770f1c89d4f9b8a623e6a633c3a9261905960b28c6729261cec399864928c13eee0338fbaa5c752a497146498c925322a7ec5b50af953ee82c94eb9d6e113481e4c6798ce0594a7553e784224f9aa75c421292552ee2258eb682cb0a9c0b24e15802e007c04941658e761ccc0b294609aa3514413f45ad8b5a16642ed4b918be210ca551c0190042024a3a3c5ad0c69059634882a30bd2319c3a391d51aa21cec399871b0a2a10e428d822129ee0a742fd833f0c2a0d4c25d94fb1a6e53ac08693e529762a8c70a8b91167e2d0c0b28b1aa9d71cec399871b0a360cfc30a94eaa9f718bc9ff8ad29aa30a8c39d87330e3613ac2fd833f0c2a3542a7ccee908824372a7bc04924754f9602393e4a9eb08dca79d3c50d0d53be2ce83daa9a706043d383aea09316d422e9048a8970194a6e4f5d887a3b72765c4971d951d1e25f87469807440424a8f5c8e8f1a446338113021a105c04580890e761ccc14e871b18061d1c17e944b1fd6534c23384310a3d534e39d827918ce0a74601808b0226022408687330e361d1ca25937528ca50dc1a982ce9f033e0474b5375833a0de277fceff29a63c1277fc493093e3bfa3a3c7490e8e0c3489893e5097a0d4c0e09374a9d72d5459e8e15153949b687590c9081239ca633c2a718cd2a8e5518a9d15262a7c0b28a969c2b0824a604c6798ce3854a65873b0e6649b4a3054cb84424722936d4eb0bd2319c14e86350b6a18441ea94c90bf60a8c39d8615194249b466c827906f22a7459e8b2d06fe532aa75c4bf1c292cd60c4818716693d863ab8f6125a118fe31f949ea4bf1d5c92f86429c2b3854a7954c1a9de527a70ac5fb1c2a0a8c633873b0e661854650926d04f20de451a869129261c6c2e084eb29d6526c5a494c5298153ce399873b28c135465da8b4716f62954a4e8759041e35444454bb59f4229245da8b48a9e30ae490f54eb968e2deca61948e8c7b1d5c31e85409c2b1cec3998e1528c31a4438c4e15867e1cec39985fb04f21a4438d84eb0546319c39d8615194249b41bc8a351c2a530ca4b8fa116915066a628b48a17b16dc85e540d967a3e845a951718b0e102402d9170a4db0864a458ca1022a472483f81d301de5064a30940c8c7f49b431f50e7a9de49fa70ad4eb21cd383e70784051c294356205840721a953be936949ca9db0d7437a4f819efa11047c0415582aa05ca73fc499091a39faa75d4eb292e2a9aa75d49725422d1aa74c21f07754c86556859300864c82a73c58f1f81539636884229e4b3c8479484931e49319e348873b0e66319aa71c30f29320c1aa70c30f064e0c32a6fc58b0b0a3efa860c5870b1a164c86054dd8b6e469aa6dcfb3087e3e8aa6cc5b70526469aa6bc5a72839535632d9186a0bf535424f849520bd) (ReplayFast.packedGroup 6 0x42a42238ed292ab255c4d18954acf30e04911567786fe0ed2b3ac1e70e5e152ab39c20f293d59c606396699d9259a4772534f88e24d3a4abc61b0c42255ab37c3c5079642ac24f90eeacdb3d442498f38acd70f2c7a4566989263bb2892c2112249599e30e8dc8accb081410688b2acc70ae418241018f1a04024cec8dd02c2267246ac3c907962352b30c2a3125d597e0f38378acbb0f1c1e58941174e248a380c70110b5596e30d90e693771d6c3aa89ba856f198c15b56598eaa4d7ab2bc25b04fd59563ac8644aca7082c30d863c8fdf1fbc19155ed807657b2b28c0db08cd593e0638c36934718744d1564d841206240db564b8dae1d54382564983ee1d32b23c33f0fd31a9c19b42b782420d7415b87e923d559160ca8372a71314bc296847a9597089c2c685df2712457a557caaf159558feb1f894ca23b1d4c88e564392820f8449a55d985720cdc19a87392bb159061778493264158fe300895080bf16ac02f563d8e721c624a9c39f0742254ab1dc1f102ae41fab1cc4ef105d55ce1e483cb2ae558de06f9635842a04129b3c21526ce1502b19c61d24bd58c628a84b288f3130423c84b6865f0cbc12b48d591ca4ad446a562f83ce4662b16c215292d58ae10d83baac5310fc86d5627853624bab12c3570fb912ce1e483cb0965588e30d94969c3f240c70f88fea11f423c849848d20dd4a2e0708441089a4a2c8d693929aa7031c6a956218c660f1c1e480fb08d9587e820905d0926418ab0ec1f103d207429cdc5d9084539f687e84951eb139961e383c90c4e11b270fc8cb0806008c1e2801b1166023c70f4e23927200ac01183c500364e6c96d88b3097e23fc04788cb02a6387e03e8e231c3e399424a8e249c3f12442468e1e9c470f141e58e231cfa126c7315353832e4d4ab0dc62708c958561e383cb02be0584b0a510d81f64432b0cc2b92b51585e3ae871aac2b25bc5d389a498b70f2c49c891f1282234c4a28c5b11e1584e3538337247a50b2b08c191029a07427b9c67109053c76964950b039d2ede300925e955f0e345574acb955e2b2c5db4f05a0b63ed4173908a9df33be417a8f1c9df33dcc78282df1df13dce16e82f71ee5583e3a684d92be1518e389870d0e994e860ce9462a3df3d4424a90ee9f1b0e049d04dcb889a11046e54ec78a16082c8f74e9b9d8e3a6c01e8f8c9d8f00ec0218ec6ac1b16e435293feac17133c37850178a0e14045b54f8b9f16405ab04c34706862c6ab03c5e90bd61d32967c0ad259d2a162c98a84ac0b4214b01d06908963afab00c6930b4143060a6830ca09710fc8254f97a182524c7cb85811f294266344868f0af92a16021909894eb2a141c28a74abff1d8c69455fd8ee6568a786d5b51dd11a167868684a14f429c29140eb81e203ac21b55fb819e51020c7c35d031e099aafcc7152b1957de313945681370f5c04d83d4abeb082c2798540a6bb1ac49ae5017a02e3e623fdc4cd28f10da61c282ad06d21fec9a855f38bea134c21c55f1aa621222af7c4d32a1157b632d93c0abd719a4af4c4cd09113c7678e82e105e6404a78ecf3505b63c72af3d095093e41b293dd27b020557961bf9280abc70d14a605487a90e458256ac5630ae61a5a560c40307a92abe5578acb15aa2b02af0c0ff0551401615690048d5314dc35455df8cde0b3a8f0c50f23c157762b28612a7c3196c08d93e0aa7f0a448d341dda6da0ddc37486968213011ca9f41038206077408455db873e057c3c355d983e20dda421c5410946210c42d55d78eaa062427f8398a65b03849d244cb8a824cb426555d589d61e4aae9c6e50fb152163a89484aba316142058780ab9f15842b68696ab9b1da43c25247a48e4962ac5c7692b15572e8d68d8cab93065c28c919504fa074a6c2c61d0eae3614240505f899e120a792d05f1e49571e31793feab8b15ac2b982cd285956e6adc8eecab8751e45d355c1883a4ceaadfc17f2673083c99c4c5f98be422215ac121056956f62c38236a3e747cc7d155bb959251f2adcd0b3089a43eaadad5b5215d56de2f684388bdf17bc63d52c3a58608026dfc4411b7d429675b90a520794ee6a3c93b9060d405e7c5901705c23d02a73c58529cd56d622690f6ab6711347d947898076457c3c480c88f3b109c3ce55b1821e468aad7c5770ad2184aad6c5750ace184aad5c0c32345546e118951a9ef70e9c0b38f7b2b531a9c19c55a785760cd2ad2d3170399568e2d385c4ab430f3444e559f841e084c4e6554b8456027c3b75027803a552a78cd0271e3a124c78c5027893e1254813559d8b3a4fb2acdc587062a33069798cc098ab315411c5599a696295a8c1c4812306527a68cc4ed1a324cb444c5597832e087428b81d0899313e4264485381be4c2a425c853109556561ab91988c630ea4318874cab27086406a81d2ab2316c41fc5579833e55e2ac7c40f2af556362cd8612ab170d543c2558986a21f72ac3c81d234556160d086ef06ed560e451880f076956062d893feaaff07a40e6557d8382054aabdc59f07a9556e1e4859b2ab555e60cd802caaef189ca1e52d3843247221d9d2d3076555d60fc84b6aae71b8c27452b583424ad2a44c7c729111bae37386eb0af955c631387d2aadf164424786fd05ea533aab6c6e30e3555ae078846aaad302e421c55678e82117425b55658032))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6a2b3c4c105a20a8431b85790056159c00d963102ae235c4c9899b0d2e56b409e86011ebd15be1e482d10056006c1e5856f097e26544cb899302ae235c09e84711e9115be1e482d10056006c2b789b1136a26ac0ab88e9027a11c4b35456f87920b4412c85790056159c2ba83c50ade006c1e383cb0982055c259842300ea1a7c46f88e111ca11c4b3590530d9259ba259c2590d8a1b449cf41598792056447543c9854209641e383cb174e12f425d896d1326266446b815f0eae234a0acc3cb079212cc9a992b50af20b442b38697003600ac0ac82cd08ed23ae16885790056159c2ba856f003623b425f815711d626c44d288e1135e13b409e8f4a91d7006c01582d102ae12fc12c83c5078e23ac4d588df134e13bc34f905500ea5392475c2a104b2245c23889b511ca1d5c4754917878a0f2c85590e909363d22476c3cb132a265c4c9847109ea43a246ac7591bed232e46f88e511aa23b4465820b23c123b646f82d1054218dc2bc8567078a0f241e580d512fe1a5cad688ed0cfa255a475c16111a704f4892469f85421d5c12c92cb1c4e04f4b0a44f1878a0f1c27843af812609641e283c719b21b4472442a191d60ebc4a68923054222dc34f893111a609640af8df1041a1e940b6810722f2036c73289348d3f0ebc475894d12460a84908895a85430e7c12c83c71a420a8449a89170a6203a449384bd097e2504469894902c21a7c9c1821112721e7c3d188490eee21749a7818526562514ab98950924f0f1c01183c5003624c40498cd90da2249a487c25912dd23ae03a83af04b2255425e84bf12b223ac4d689b917f208442809397027a04ec4b2890f2a4a3e844974971a4ee14fa4b4c5011f41256e1e283c7273625324aac905054e2532482c97111a50ebe482835306aa0f1c1e58ba712aa1b243688969129a006c0118093078a0f1c1d78cd912b50ebe153892f041e09641e283c7075e20243d18971030205fc0b089951c5a0be4736497192ee24c21d7c92f041e09648bf83af27520e244b9897112ef01f445b4973930226644cd851b1c4525c61e283c71c5a0bd47364969920a006c011895501261b441e283c719b2235a4aac9550bb20f141e38969084525be3ad92ee92d30a9c9084955920a0d544978353078e0f2c5d388eb136625940b08259097e26b44dc813d25ee45fa482c94d054e255445992332c420f1c1e58ba7120925561e383cb174e07e4732890592aa484412c83c7120925569088958920b234c45b89312c8624124a9c259078e411a493c2591c91241603e8e4691f31a7c9a748f38c3a572ca4e48f1842a0f1c1e487570902217c4a9816d11ba594408344f1a422108a12cc8d304b212fc498895504b212fc2b383c50ade0f1c48282a711e5096612c88f318b6598212cc259078e0f2c5d384c084b3252447884bd11e613c41518259125e0d144b4896f12ee0e0492544f1842223cc12c833f079653a4497834512d225c44b784f1245e25cc4bf88f891e323cc12c833f07960c444d194e9125e083cb2e8927129224e4278922f128a25fc47849a391e659844dd895512b20964b1f89271292254480b89a2843f1da410f919892b30f141e3939a92ab008c00d809311e612fc1e383c915a60cfc14e82a7054625544978421041e0d1c62d8949129a247c353875b11ea58fc93448f58eba5242479c8f5097e12f412c833f07962564479892f124e250449c8949245e3464478894526a625fc275967912a123ce1d587692c4e23ca668c1e92331256619f8c5b2c4e24bcae6895898b70d14491495984b223d425f84bd2cca249c45b894112722524491891711e214bc06f81870a0a576c74a495381c24b0247ac953125e023e2b3856f054a176c011801b011e0f141e388f492a7254c919833f07560d14154965d116e24c448b8923094a01f445981f91cca24d4b2192b9248621524a9c0230036023c1e396212c4e0d1449a965d116e24c41f0807d1cd51fde1a587f70f7d244e39d871a9217102c7fd49038cb6124c9e0425984b20d144818922920f18047b049058bb63362481c259068e0cfc481891f2c320ae40f8889a920709641a3835b23ba247a47accd91261096619f9627125e1da48cc821f11ea096445b80df122d23d63b488f3a33207a491988b284b30cfcb13892f19a21da43c282590fba240c4a9896f02be25241e583c9256a254488e894491671a9c19d44a98ea6150212cc33f19a224bc1e583c9256a00ac1e2801b078e054c12c82d10fba496c29084a902763d4c79e8f45092642fc3628e7d1a863c02254ccd107960f2495a892f0fba14843b49199043e080cb13891311e6241c4858e1f11664cac25e885d10b2241442691b508e20584254872b0d3e223c47c823f2bb1096619f83cb078e09645d3802b0036054c668892f07960f2495a87dd0a42316a12cc579067e33442b386970056006c0a9962700460f142b783cb05960964783895906860c4c47a8f1902763c524acc57900560cfc66885670d2e006c0a983c5079625dc47c89590cfa0e3c8484cd1925e1da4b13857900561b948cc81e703d20de41bb827924661c6435a869119a1496e92d84ed0a0a241a92dc90b09f226d270fc02b0036054c70f51dda466249c15c9646a11b140c7d04ef7a0da124c8464ee38e721c6a4d1cf8d23ba496a4abcef71dc6) (ReplayFast.packedGroup 6 0x18743ab88b523be1f8c8da886111064964afa864309d6250c2fd86e30fb120de1c188369197232c49548d384621c1c12e48cb8aee232c1bf88ee9197251c45ec7b911dd22ee11888cb04b91c1e30788988aef08cc118825d243e24922bac80b10de20343ca8027046252743f58d7e87330df41cc43c9806a54021ccc3412009097612e892b0792097401382810ad215dc11883990552184c13f80d511f615d4844439987920e641538231129e249445e88b50eaa2374403886d0e0e09fc2fd8f8d088a3afa383c8b5004e02fc6e74399879209741cc8707125622f44a78925117615a42bb8231054e234c47748bb84ba009c14082a911de1b643aa8d0b128622d4a8a84fb101a200c94d470787921c1c45e88ba91a7035446948bd929e0e0449248bb84ba24aa383c39907920974383898d11fa25e44c4850704ba26343a986d9046222ec13f85fb04ba2634ad782a71b3a22f245dc027017e035445e80df26cd1c1e4a787551176201c43687070a0e251a45dc3b524f2239a383c75507320f24013823111761c1c2fd827f017e488c4bd890901aa332c46248bb8db2488c4bd4399929e09741e481a511f6249412e892b0a263514403886d0eaa061c1188f8d0fd60e621e4c94f046608c41b9819504ba22ec1e448d78cc6340437a48bb92560e3447743c984ba08cc1188373032a0dd436a83c91256250c477820909fe575c3f592d684bb0a8c12e48ad84364c4a12ec2a504ba251c0138231116a252c4a782150c3a141c61b925f0fd717ec3e7c0bf04fd09764a787cf11ae09723e7c6d10fb9097615287eb04ba22ea2d4c835257109764a58751004e187445683a1046608bc11887cf124a1b64474827d0aea360c8088fd3212e396c7f88f87261201642c3825d0b5123a611895af04fd1fae3cb87eb1235234e309827e8fd708cc01480190fd522ee2b485770462184c44cd47104fd20de4b08797aa4a08cc1ab956506090e7e19f82330d220c1a013c915004e0a7445a4367873e08cc1178231201a3fbc1b38fd0804f009c48a829b1255009e0138215122a22644788797244623a44994797922a23b407088bb122a009c478837f0702186c4a788ef11fe116441b882d0f2e2164441938d24b2113c46948ff884a4c34213894291e30a7c4a548bb91762452476c899126523a6996844f2cb522ee45d8924804f009c4a3436786ca0c861b3831f0642471246fcf6d1eee0b5c77e48c9842e497a460c213293d22ee119823106e60dd40f9873b2a35009e48a829f05360a7444c82330ad215dc11880270bf6184c90f926711be230447780c7119222f445d861b06fe4a82460c8c1018e240246fc5fb046608c42b485770c26487c4a588b5125623bc492837f11bd009e14d829d1132009c05f94710f9e499c47488c91342262c4be89bd01c232c2475c7670a9523a605f8899129e23a430d893291d318043a88933116a24ac0708213236123960fc82988fd71fac0ab8ef891af008400c808c804f22642bb8027086e15a446b48e18426596a46fc213274a036c87386152a3523761c0951491af0064ac3489981f618cca8d484b90962262469c61b2939232e307827f054e51c2463c6d925ad208684a8f8505c6403a3f5c57b0ad21a5a3e7c233046259123dcc50924450cd61aa8233045e0cdc19a873119a10f260d083c88c5b08cc118921e8c3f18b414c45458422151222dc3510f090dde39c87312c5e0dda214c3e1105a212422d872b223d0ace3199448831709242aa82b282f3197420385ab0b1e00dc1de805904520b64189805f0fa21f3c3e588210f061fac3dc8e9318ba02041c882b30c3e10a4070817902ea062c7cd48bf895a331a45bc01b0eca176491648af8d6a1b043a646ed839602c4952469f8936125482e45798b4e161c2e34575929618044a7456f8d4616fa1b4cc23180a309c610836917ed024602480908acf006c37486ed1fed13c617193c0896713e4288850518690f2e75f9085035e3cba1e4c23304621bbc1bd42a189d2138c371852684b309641c5838915c509665f1838d156905665b38aa116824c545b5408f8eb2367a015c5950c25008e0118e4f081241ba011c407080a396200dc159011e00ac00d82a104b2008c4cc84bb0442265446b899302c2083ca4f88090f4605f40c08137027601d447f80d5078b32840e641598542023c3ac801b04b20564b1083c5117e263c070890526bd0f160ac96210542023c3ac802b04b20f14463899f042630f4a4f43c582b2588445b84bb0542023c3ac82590426527c4048c3d0f4626746f888dc82b3023c1d593230541023eb30808e805700ac487808f925e006c047402b921e598200dc02b0036243c497402b897e252200dc93904b200ac1e2801b079605641ab952502a63c9415186c509e105660ac891e878f1d64adf43af841e1e9c636415982b2008e201802300360ebc12c83c5078e01d466c86d112a6101c81e415985a200ac00d83c902ae12cc0ac857513490566259801b079215bc2b3802b05a2055c25f816102b226ac2bac13d04b20f141e58f491e461b24b3641598966056427582a10aea493c96844b380360f240ac856f0ace00ac1688157097e130c27582a1078a0f1c47492d10966216c21187af00ea23c446588ae8aeb006c1e4856f0ace00ac168815704b20f141e393830966)) (q (ReplayFast.packedGroup 6 0x1a6457c931912b2252c5994699927e2d0c28d8b6f042e13ac4a88b7123b62194407885f10de21644a6833f0eb614ac28c8b6d127a0e6c49d861d116a49e44f985c1043203549228b330dba0df44338b0f0d3223d24acc93f1686146c5b7821709d625445b891db10b2214428c8b6d26322ccc98f936e92a3254415389f292a313ac49f8b430a362dbc3ad82170a822164428882d0a322db44a88b5b1b163634599931915f12546307875f12a217648c2495189d624fc5a1851b16de1d6c10b854110be05b45a8829f15f2215403e8a50929b24fc4ad8b429297362c5ad493d927e2d0c4ac8961127a146c28c81cb16de2db44a68a5116de083c3ad854110b2214419f8347068a2c3c591894b0eba1a9c59986d326de13042e085d908362dc48c8949a927b25445288959127e2d0c49e871f0c221d7438d87390dca232c599837d161e053c4b2833f068a2c8c91e833b1212033c88a496592b21d74785871b1ee61c7c7048b6312c2587c4a8893f168625643ae871b0dca2ccc1be8b0f0e3e183c5b8875914a204dc1a98b2302be499c8928b6e92a325444b0893f24462d0a4b0c96112a1258e1668f6692c314045b1495b8a3625345b7495992a24c3c4bf8b6d127e2d0c3488b0f16c613b45288957868e3e824a9c23f240a16cc072493f92a62db449f895092a7086c3b1819712fe1464988493f927e08544a9493f89de24fc42e91db12b124fe4ab962b067e1e8c1aa8a5116462d8c0af9106927724ec49f877b02c62cca4acc2a516e1255e10d8577161d255607c802c92a70a8c4f94951a4ce2dba4a7c1e3030125362758fa092974c140f887f281a3034483f494983ce0eea4a3c92704e231dc2be4945831247ec64091d28997062410584ca928708548ec4941853e50a249cc5710b6616c4039802c926f1b8c38c4935a90e38bc95349338e821ccc369493185ce08da497c227281d0406070816100fa10a408045cb8a0e2eda2e4c04f279915362e5854d0b9124ae2da951c91f3114c8d7853c9097212c47c401b80364262493c01b28f5042600d81088dd7006c3754925803655e2491c01b2b49248600d9316923f006ca8640878036021a48bc01b2a0d245600d9238921f006ca93490d803654aa484c01b2575241600d95368b9f006c2e7490180364aca0c1c01b030523fe00d8c3a91fb006c68948fb8036323a47bc01b272923c600d938691df006c76f48ed80364d0a474c01b2561237600d921c8e43006c39048d38036473a467c01b22a1232e00d91aa918b006c8904169803605a2016c01b005915f600d857c89e305843ad92ca891719c4267848a805319742784019805200640ab41bd8ebe4cda010c021003206f2461c20f29a522f63258651117707d4b24436784160d9a45cc75125c922d630e965491630eac5574899842e460a41bc58718e11fce1a996188f2f19c482f46478b26539a310c587102915de3b495948aeb085cacf419b82ce569a042c19b010910363ad8c1e81e7006c140802701e50e7e310840c86cf1d4c99e4335a97e55aa142c2050c8d0a0e1a3943284bb0e3ca1241b78c364afa0c8c669196d06360c8946c8297052c12e81b724ce251a0a5c25d02961d7c0db860f232a08c413f80bf054a0a9c0c6828309de052c152818d244624aa141c027130e230c3ad8dce82970a0c0db814b01aa24840db8233005208bc00c86a70fd20cf41a9963a829706dc14180d5046209fc2fd8335031a009c495894b0c3a052c1a0828512350cd61518282863f03c43e942ad8a32564a0c6c1b7031a035412e823104fe17ec15382a30466487c013894b124a24ac30e837d12360a14a60820f119d0a161cf825c831b097401383a104620a0c2bb88b501be0a1410982ad0a5a0634307827f017e4c2c4678233045e057c0b0892126ba24f2156c25d05061d7c0db92ff12850a1649582a5050715dc41b8797129622d441b891b036e09743b1821b2b920cd401380df04ba06dcb15833f07420ab41418943031a1dec3f98947097624f2141c20d119d06de4778285116a0a9c1518283046608c412e921f063e2494495894b0412579440687b3030e1d8493584eb126e06dc09d88ce863f0a8c12e82330462487c492837f12550a1607f8367050a15d413e8577030e081c0638c8b063e0cd619a8920850b03fc46982848e0f1d84973436781fe08c412e870701fe0d9c41bc02705020aa21b3c7970aee0e0c48d4283846608c412e921f0506232c1b3897b106e24221b3c367119622ec14182330462097490f897d121a0e0c462436786ce232c1518575846222621b3c8b1004e18742fd925f0a1223ba142c02705025782141c575128e0a0c47b82850f7225aa142c2330462097490f896711ee061c15182a5117225d43ab8ecc850708cc118825d243e24941178fd111ba009c4a38285050622f4458852b054a252c3ab83669163085c10a820b11fa0a8c45848c58f2e258a2bac231004e0cd44748989121215d446282a7136e18743ac88ed017e09fc2fd92a091db08cc118825d243e25eca53850f135115d6474833513122424119823104ba487c4bd88dd004e08bc07f80c728e23aa413f82850c1e26dc2ba95e491d30cd445e48e78c3a439a45ec8bd12550c7e01380df074208cc1178ea91d5a0c7c98548dd91960a94465825d004e23bc4a3894b0546) (q (ReplayFast.packedGroup 6 0x26fa4eac13b027a27524e5c9cb141a04e44ed4cb999723a942c08ea29973161c2c68ef2996f37fc1648cb382ce22ca63ec6eb18f932c60b484b6995f243c655c1650e69327e05e802c992b04ac0b84c9185da0bc47da4c8f8dfe1bf487d436b86d609fa646c2f505f23cb2645c2f91e5d320633782ca89bf137c63e4c7f8c9a50f263ec5f50875137626e88ba98ef3fa47e886ff1fc90dc61b882748acf0e942b3853698eb31d417682d51e2d31d679182e1200d31a60ce81990059319e0b3813498cb23dc08a4c5b99a651e2418c13d068e1d6c1c4883086a30ae41a84c57881e22fa629c0f30531311e03680690401310e0f991b9222618ac2354c3f88164c8261ec583225130ee953848698470a441004c2185ca3a4260fc02502ad2fe60df820097ef011c0a84bb7976e2fdc7ab84991e752fde246848f1e812edea508f5a96db1a9c7b84b5b84364912599c2f92951139621b84350bea1392591c201124205424a5c58d046d015e02b894a95f3015c99f497980ae25e2495c057125525ee02b897a915f015c4574aaf80ae54ca543c057259d294602b960693e7015cb0749bd80ae57c24ddc05728c526e602b92c2936f015c99949b580ae451a4d9c0572bbd18c602b86309363015c99a49af80ae3dea4d6c057294526ae02b8c7e815b015c05649a980ae54c2332c0570cc9269e02b951e934b015c93146cd80ae1b324d1c0572a69054602b81508b5f015c2d7499980ae47a24c5c057197519be02b866e930f015c89d498180ae4dea4a9c057270123b602b88ec9263015c9a048d380ae319a3a6c05725f11d2e02b91ca8e87015c902473d80ae33ba390c0570e411cd602b88d28d2f015c8a5468580ae45f2336c057226114de02b874c8403015c1004535808a386a299c05712960ff20fec56d0cda4a5c19e41f78b62500202bcdab00ae10846f08dcd1b6207dc0fe8d4319f107de6ca95c100ad07be0d6878881cf15b42b285da81cb16ac3db405783ee039c67c805703de1b146f080e518a6161c2bc88790f8e24c20f7cdab03ee039c02b833f03fa1cd43a18c750da6106c62b81ef1b4237d46218987296507be0738c7503ee31a44cc865b0d2d039e0fb81ef00ae0cfc07393f71ac1039e0f785371bda07f467c8aad0f8621ac2c985350a66039c6ed851d0de608ec33f8657240e375229bc5350a66039c6ed851d0de607bc67c803503fa369c4c0842d8b220d3e9f4915e8477196c34241ef83de04dc1a786c5150d07be0738ddb03ee3b840f741f78a6614dc80e41ef81ce376c6c4805719f207f429981ef03ee14d411d85930a3a147c38a81a5039a36943a581771316453211dccf900ae330c36281770475015e6b4842d00ae31f436889531971015e39e80351ad207f43688de100ae268c6d5473d885a1cf44a9c13712a51cf62168c3f0e7a35a2216cc6501ce376c2168d6903fa1b446f080571b2a33e4021840b2839268e201941c869f039c6ed85330a6a0d3a4d0c7bf133f1dcc6784697988e315c0218696933700d4a0e465f806a414211dc1fd1bc2039432f823a933331d4634849318ad262e08c811b131610fc6f9498d8cb634d24a9c0e71aea376a3a5ccc3199210fc66a469783fa315c8c38c748cbf45bc34b455f8ee615e20fec55f0d9207f22afc65f1a0e361c179855f1aaa335c09381fd05a2039c6ed93db195e1cf63688cb88cbf197c6be4697806a0164041465f8abe0b440738ddb05ea0bdc66f8cb3024e197c65c93db18f9197e36881fd933607f46b88d5905ea338a0fec99b0abe34ec0fe87430cbe039411f833b222e266232fc9990b2e266c2af8d3b0cd608cc168874b0e7a07f439a81f70e86445c77a833b06f21a5c4a982710035157e4cd82d10abe0b7c16e82db1a0e338c36380e71bb6333c65c865f18f9157e155855f0556267c4c68ce6933f0b444cf8cbf01ce376c65c865f1919267e4cd86c71ab1266e4cd899f1346266e4cd86c501c9266e19f8999067e1d0c0fe823f0676266c4d089a385de0b9c6c349a19336267e68382eb19cd26763ea93dc93370cfc88b8d1d19be0b4c67349999332266c65e82e7197d266e17682f31ab126666718cb305d2339a0dbcb13161606dc58a499794960d1c59e498d931a361c16d8d54932b16cc2ed48d786ba235a4c9ce050875263e01d93c0931b0b8c17a8d3c931714dc29a8d47192a371242bc2e510ad20464088ad8931300fca0e49878cae196c32e92071a99259e10789668a73058489240e781ce370c21e8d950a72039c6e18445268e327a073cd6f01cd260632d865d1b3237d46a0453981ce379c2218dc281cf14d429c91bb01ce26046d1844f19212606224844b195525fe1eb83d5002615841fe4101841a04024bec51524d52046a2c8acc86ef0e04408435186a20ddca2183390e5e33424bdc6512ab125e6022933e92ef1a4c345857c8d0b164c02184930d0925d666982ce92e718742e5496d8ea218049d5496ba5ea0c524b3c161198925963ab864492c3037c4a149458c02530227fc4ff1289256e23284bf09760ffa4acc5092c9d25462839222929b165c34b494b80de33aa49fc5d70ba215f2234d4cb08d2105c569446981e2532c23495c708cd24f63ab92829277031c8cb46dd83421bbca0b4699927e2d0c275851b0a322dbc5b6821712a22dc48ed885910a2) (ReplayFast.packedGroup 6 0xc9c8e5c66f230d159e3b2856683df0bcc0f744cb89e6132a883c211220d46ae10791aa9247052c491511d8a124472831c41920c507f633a81fc90af127c42b5169841645a24bec76112f93cee3398f3aa3731064ac040858dce02128d8c4cd0ac610e4012856509111d0e11f8742a35f125c9f041dd832a07728d5c61d2bc5232630d88c89b9314246e446cd8bd21b3247ec14b11f923c6a0988f09313169c4c451978392070c4bc51878c1a052c48088dd0b7d460e48885c495bf4dfc88e8adea097412c82c4c9199224e7a845d08b20d2127c797517da07a3c8c24f905aa2f7473478a4f6f85ea0b7c7b75171968e2c4c1a38a54a2af0ce4a0988c4a173436c7738441215936ae2488dab217145467bb8a852079265e4cb8b08a297306c1c78ace82b3056460c90171b4d451e33a92bd22c944ee0b98d5f004a455a484d413121144c682c903d08924152894c2730af929c65318341068e29c2826c43f209944960978200a24305a483784b69d433a84527511f96622d945ac8af72c722d9a47bc14b11ed371654e8b57071a2cf2624c7650da52cee59d911e95a3371452c4ac7958e2b445e0838318012b46624838917652b1e5688c49158d2ceea64838d06fe2cea88fcaab29fe2a6a88ec50f0a2630ca85fc2bf06e50b061608374876708241d950b5841e0e2c1d9509f978229ac5f68bb3041e0e041d94c1996fa29545b38b47285e2a9a1d9c7550765302e6198c0b07023062381c7550e06221a84cc71f126e147a83bc4d70a45395e83b8e569ce30dfc6034e17922e558a708ce711c2210fc70b4e71889a11047385097816e09d26d3d0bf1b4e42d45db509395662ee41c68bd2a0f322c4a645077a1263e14acd9076a0df254c4de47018ea61c042a050659cea42b420590f0a0c74a6495395808d531aa429b4367870e0d9a82fd465058d41769798abca0a302e421a5045988e469a818c6fb1cf5383e0cb8e0ea03b133c28e501184120eda807d1c10845401e37185369fdf3fbc68c5005829a053c0164e0f83ea22ec0ca8e0e86df0dbc4d54ffba91622ca7fcd0891d7e11348344ff7893e125c8354c9583e232544dc830c9fe3011caa14fef922a1a8c47a4fd3a75a105c2df4f9b8c4618944bb89329f1b08fc129874381521d0a7c3d35d23822e9a7bdc92b1be52b2e1e08aca9e571d9432686bb0acd393e269851c858b393c81781771e550b0616082c506b13dc62048e3098fb469c00e8c7c9ebf088408a4f5b8296074c0ea804712413d5e49284e29ea707c405e88c49e8b07c40cf867306793d0605c8cca9e7b24844dc4f3b86de04bc1674bad97622ecc9c88bac9e6f40c47218f7522e240da796c379033232041ba45ef8bde04720cfc19f033a1bc278ac3a7118a00b4100812f06793be620b856e9de700940b94eef861a49141674ddb8d4e29446ed4ee194a225da76fca55168e0d145924e05994246cc8e48e049db719b40a94ccb8e96332a767ced71d9d3b6676b8b670a1e2a9a76bc5090a022a82767cb7509fa2a9a766c0b12be5375e2258dd69d0f010474344138092104a356c6ad0b7d3b166f78b0a9d5b47cc74e4b51a9764152461ca4b118605845a84ea98296006c38c4ea580ae37542994ea38e6e3a563a486549d2313b457348818e622202747c66d27913a3686790b1080a43da732c2ef2641396e2fb8e509cb310dc8d14e51874e15f46b8866f2859391e59e949516a538f659e896f16a5230e59e88c3149538e605b802c997b015c65e82009c6f147c49b85269c4f1994337830c99ab19cc1834c9199aa32441778f509c4742cc9448f389c3f3cdc24b909e9c372cdc36c8b7c99f316cc6238cf89b470e9429b86851b45383e52886f086f70664100812b06f5356600e8d589c0b015c2004df5935247f25b6c76916d937ce02b83fe9bdb311c1284de78b0e45326f0cd710a6d376e1a989770da536c66d88e0f08163b626eac423097a515a6e7c6a706a623d26e6c75d1345279e4e0834513cd37161a28b289b871d0c12b4db19d8a3b3c2048e0c9b57126c5db4da7976e127c85f4da58bd6368e374857c8d531aa4356857c9b433fcc2604d9f8422271a6cec01b126536661d4892b237d11f6375847c9b2b125424f8eee9b1726a46c4c95323f9361e7448e8f09263a326c1cd83093612748224d83a082127c8314d7d89323c9a6bac92b07f935c635786ab0af9139e49284e69adf18c400d4d698bea14da6b0d3e70a891b0e0d082008d6f1adc361853699473b6c2498ed683b33e2c0ec840b1945356601281709aab0b8c7574d4d8d7a1b3c29b4d478296232c6834d419b2231442058d809a7b41a4843840520e934ee7fc8ffe921738dc69d890b1c7134ee20284071c7934d63b289771993243c3694023804633248324d218b7e232a68ed14323453466683873911e9344e3728d069a171a9c369432f8b760cba199c23f015219bc1998a510af9331666290689a0f1a44680c75d0e3133e612b8921118a0802677c1f319d707ac0e84ce78e721cbc3694ce38392070c1004cdf931645ec28e4cd788ae450a66acc911df9334615f802c999f1cec362871a999705c41004cc9a0f2102c7284c8b9916422a662d085087a41f2661d0751caa101c8344cbf921e1cd265ec4b507f532ee093802c93ab044408582009397272c4ea89c5027e)))) (q (q (ReplayFast.packedGroup 6 0x28d49d442b5883a12fc20b850b05524ddc8138173000e0d6420b86cf0a16347c154828104fa12f48e98403088a3ab474482b5259648f42c38c9304710ad627582a906220cfc03283270526370c23b848b25ee0ad47114007897a001a6d5d3fd23e5225e32a918528911cf677f94cc888b42e47ae84448307151c98f8524800f12fc00341598d421a8c48040078296001c3b285d902b2183c0c186548c3f4b2ca6b923c82b3001c0ac83530a16409c20b829f0e7a4eb418690ff241a4cbc6d5841d053e17643b282d10296100c35e861f0caa09fc2d0862311ba431413a461f82e625ec8c386e721723ab4965923d29ae3a6c80b8b75084e2d72003c1590a160aa4003875d061a43fc906814b15f21c7c38d82790c22093c4654007883a105c285902705524ddc78a81590e7a0d4c168814b08060c3490b920d121a36ac44b82a9050209e414c861f28fa00ac2bf8ead259648f400394d69e2b17d421b473d8a4e2be4186415986a6142c8e981592416183c1a981590eba142c8e992350e7a1c6c90582fd204e052c20b82a904f21824308937724b6243c4dd863111de4f1c32b827d080653dc2108ead1d120b4478a932125713c567568e891e0e535c9654159883a3c5424384170bb21af4285835305fa3d043b2829f275a056431391cb2309056617e833f02b20a7c17e8bb70bb2075413e82770baa4de4684911e9e83474c81388730a4e14748cb81cd03d6464c7a0914324b53d063da92b50dce0b3a78ac41d082e142c78a83531e813d16528802a9e830aa49bb833f05fa121c5db90271e823d14a41889c9e8b0aa417e91d3204e075402280dd04ee03cc14c925b0e76317c9bc8b309e8309f40ea81589e2b0aa49bb835323a6409c439851d090e343416785730ce610dc2744e3986a6482a57cc047038e070457c4b238e760a62458c9891e9d142e28583590116052c089810d01122c8c3538e391e8208040b3810f11623c527a0c1f1067a0a2c8ba92969e2b0224591810d0226022c0a5850b06b238e45fb8477097e0cfc03a820102de4b3a64ac7891d7d142e0448113021a2c8c045814b0a1600b405b820106a612f464a4c399f46111c7d94b23821e2c8c13f461f8ad6482430f4b2384f2022c044814b022604340878b23124619b40168921017a30e49a44cc59f5a124c7da4c39897a3d02591c27916450ade8748ffd21b60adc80f4b23811648ec14e8b22975b4c5c39a4b2388420a9c25f814b01160224089810d021e105c25e86cf0d7a422c61c86110e361b94371873b0dbe232c241846b0ade3f4c6af832d064e0d4c5918477176e33145d68ab506fe2ef261cc6bd0d9e29440a585fb067e184c62c8565252e36249d08359012e3c545db80251e8a1cec564846718720b349e04f4594a2052c2fd833f0a6e3d140cf93daa743052c1a9850b1e8200b40a9846727420c3431a89b2a117052c2fd82a7067e13ac29392390a3e26ec1ac809719a6249430a8201065211dc97b908b15763d8456353db88ee0dcc1d953c188ee0eca7a0c14b06a6142c7a0802ca7532aec31e8ac6a74b347413f539fabe6468a9cdd5f70ca94e5e5038fa114214e56293889c9163055c491450b8cda449418643b3977a2ebc5f18bdf156a22c436c850b07653dae7cc82df1ed54e46a0e92caa71b383c0e6538796d62d044a88b66a7071d5c3a88c32a7033a248af537ba3ca24aa9b7c70f0e1237827a2c329224a0cac100802d14a23d1429b5353818644f271cc329224a38e4100534fa852468a7aec44b1eb94d0e0f8957ea683119cab5862b15194cfe2fa8a8ca67b24942745337867e22cc7504f158d7a3c541ac44f197b62f7c5de84f114cd4cd69bc82cea6672d044b78b66a6470b34a1b89aa865f0cbc94b944b23ca14da892c12b22494c7e37585369b5701140df81c515f1369e2b18274976f369c5db849d1b554c6e3848743119d2916522834114914b9e58292e716254c5e126856ea5eb161c97a8238a62b17c42195313960e4c464b78b12a61f2f3c4b78bb8a0df346c2b995e889bb1374837530b8be210e2982cf8f2b663a7297fc8b30595401e3ae86d29ad31d8c80345f18be235a297cc8ff2ad54bde5ef8fa1177917d62f885f51a994bbe2668484a5cf2c5c1b38a948abf157c3df44459d92111485152e58432491296bc2df05ea3db2967cb0f1626290c2788b06a59753e485752c39a6e4ffc317831e95ab2b54ac6429780ca0a5c6e1c9a31b854b0654a8b0b162a594c58952bf82961cd295dc68f0e694ae69e090b2a5671b9413a52b1874e1a9c5284c598ac23162950c61119913a260218e88a537487401552898db20eca941c72925ad49de3ae8cc89bc30e9c6f05269a10a3b9c0d68f4aa4c74ddc68e4c938f7a1efc8968773192615e4866525b886e10d42b98974a49f0594a3e523d9faa3aac2208fde856b3c6455687bd0fce0ad47a48b3321dd48e60b289baa4675124af98536a45b14640ea4ad195a22d2a478c6a711e148762b585630bb53a1e01e8e869d1300ec01f8e88a42305942df8734a41748d4683520781865614a144b1f949a2c7c1a28b3ea40b0e0459b51fb948e0e0452c516396622d048b18b6696632cc45a0838116d52fee1c68bfaa3e72b145718381159d47a60f681cca3c323fc23551dda3ca1d0a8ecc5732bb9474e00b920aa39f) (q (ReplayFast.packedGroup 6 0x447e3f48c6a89ff13fc5e450b99352120a12fc30704be0c3a84fc14d0e41422e00983fe98d7291463550778df63972825d27d0471407e825903c9ffb27b459e8b4d11c22d527e9c5a513353eee2fb86f09f4f1d0c8224f7f84ae0a622dcce2f0b713d7666395d89e832c845a0834116193cee11885f312ee253278ad2ab22d1137626e82009dff11ac07c92929ddf16bc2be4cfd9ae20cea2dcd2a707f233f42dc833a9d3727e44e089f713de3c0cb114e918c6603ec14c4e39a5d215f2199c24d0665383e00995509b5707a41dd4da7a85a44da6bad65f136517ce2f985f70d2d354661d93ee8d0f44941674681809e548a2a8c6870aa21a02547d393235a2a3a69bc2f520652916b048a4499b7311c9494ccba526007cae2494d8d7e1acc39a8665129931ee30e949698e716c42ed4c5fa24a0b32612ccd3231d30763b4919896a32d4481e4bcb87462d6c0e6932303e6310c2334bc5970a149a5ddc9b3059e1594a3e4b85a4820752259c4b30a063a424bacbb307022fb23a5c25922962ef20c1c18318260e3c566436f86de309234ad3770551001e3648007074e0d64168874b021e25d413f8007074a0ea45c280490d292e16a1595b092eb001c1d3835905a21d2ca7b810f000e0e9c1ac82d10da236444ba840323aa0f3c64d8dbf1bae17b468d8cf51bd257b46e849759b2202a4361803d19ea535c6ee46c381521b0c63d474b81521d240ff87370752409c04a82a90806105c210841d232619546c8817304fa3ab46df86c38086535c6524695883a47546d3913288d31a9c4778bac87b74d3c13f432f9b5647cc6398c1a85c32d5c59e83811659060e1c5838915b1001e364800681a34dec1ff400785c2001c04a829d022604340878e1523aa2a8c23483590d4e03440238bf71bf223144c0917b059a336c13f40d185c2001c04a829d021e4754068875d04fe1c642fb92b281a3001c170846906b21a9c1ed80950226043408786cf03b603440b784bb040221cc44e40d186b2001c04a829d022604340878e1523aa2a8c260926b01a21494197852504fe5614a2882750ad6060a197c3290d861a52068c007012a49ac1ac829d021e38548ea92e50a2e1a548e68093065e0cf40f880d08d2b35444d543db812a044c086810f1c2a4754551804907b600b46e3917b0aca1d2c1b582cc89bf2d5c1c68a9c88d30b840038e1509be11a471c830c89bf1af43678095053a044c086810f1c2a4754551804711da34447f8827f038206540cb926b28a244842604469800e4cec367835305c2025414e8113021a043c70a91d50d2a25d426f889d0a4e12ec234933f1995137e033933b1a6e32f46ba84bb20ee137c222497585c2001c04a8113021a38545c2852712ea12ec9a08cca970b4cec04a810f113925d6003933b0d7a1b3c04a82e1021e475491991a28d2b4b946a88e271ddd0dbe7d08c1085c31b2400382e1012a4754367836f00ce49ac25d92c307fe57cc495436f8d2a0d6400382e100ce024c0238095053a470420985fb0226043408782a71c2a13040b7935d04020dbc30a9049088a13ac4ba8c8b170925d622284eb12ea2e1658a88c39ec22c4a1b7c6cf06de35323a9cc01070a3072290d2e519a6148234ac00705c258343678a51012a044c0868e1506a61a5493584bb25862a346654695800e0b840338093008e0c341a986cf012a104c089810d021e130425a82011e7635d46a6845d02ca21cc22242e1800e53bc170450ba74e4bec5e9439f93761112170c2e106a617ec0038095053a044c086810f23aa0cfc03a86d10d9e142c34a89b10ea61bcc4be95b715a6230c69e8ca7196a0bd42c89381073e53ca461c09515a6043c153807511e6230c4bacdc31d5923ce5e68bb9170a2f444798bc68ea7001c04a810f021a0a7417086cf0d2a0d4c089926b13621d4c95886d104f20a9c70a852519a6184c2b282cd08ee2c2459d8d3c873f2c2c5758a43160e2c3c107839e89ff2f345e98bb917962acc23884fe8ea749ac95882a720fe4b949338d272682184c56491e313451a560038095021a044c14e82e106a61b3c260850b8d4e05bc5d38201228e1374a25833c85c31b4417043b3aa421112170c007012a0a749d6835904f2044c086810f1c2a475455186cf0d7a294417084bb07661594308850b1fe223b48fa81971c1e1a547dd450b861a53f44ba84f1ab6e1112170c6cf06b209e40038095053a044c0868e1523aa332c278926b05c20c340e08ff089e3001c26043b3854e484430942e1854e3cec6a6924f0aca2b244ba95b708cd001e3648006856b40341708f2e83fb3eb424a8efc800f142c0a59027000e0d6415a83b30eca17642ea8655230a4a5420e84bf03b62374278804504ee231416081fd112e011468f902701b2465c3da8bb7223d13c6813889723450ece25f850b082e0aa49bb90271e2a001c2858d1f056a10741ac84bd0d4e409c19f80752346011404691cd090e03648cb8bb709e2317c6e18fa6856b105c00383590d4e142c8e99027056a1d942ec864b083a12fc68f827d0ea627cc528897b0c9617ec19f82790c1e473c21c95f308ee334c0ea8bb707651d4e13e864b08ca347c1ac86a712f61b543b285fb067e01d430791cf08ee11142758cdf272e427c7d08bc517761d4c7bf42b588420ad26e1c2f528fd322e6458f829927) (ReplayFast.packedGroup 6 0x59cc40487ed05f6591459b8e1b07021c0c33e835316250bee09b833f05560bf4589867d07160bea1d7cb2514aa2dec5a3815f075d2ba60cb84e295cb292454d9421163513de57484f715c9403e14e900ea14342843be84b7102542867b48299206f40dc154504f8dca2aba81dce35067e4cca81bcca12b2540be19391a7286a11da71ac3571c6940b624790aaa0570bf462d8bb697cf140427a8be6a04b3fbc809901b812e2eda7f7cfef28f1404e0ea8ef11b6938d62fd82a3053638d47dc4f75a6fe447455c4e3586aa0ee413c827d1c6a3dd423b809703a6065c410850109ea2dd271ac29b054617ec71a8a4e9fdf334c8b24e3596ce2bdc5b48f0318f5208671a88209f933dbc7be4fb9962a2c4c4f28aeb1f371874b164f7598b62edc04b8ef126a9390616d82f5203640b4acd8e409edf12642468fb890a70e844294f3581e62c8a792c0c702053c4e1649437155d322e76584bf19152d6e1d18bbb16b63b4e66985249d9b44e402f4ecba442001a75dc357000d39b6366802a9cb700f474e4e39a5ae409271acf6f1f7a0b6c8154de38e721d043a286a89b3b17b4ab44d95a6ee1df47484c8b800e322c9104c5b98b64fba5c4cbe317122ad45f093691419361e495857c991701d419f800706ae0a8c68f86c9097a0bdc58a8b0f162638d452142f785ee322a5e5cbcb28720b1a17bcdc31f6a0bdc77e4a878392070c5434cdd85a60b9c66e4d81960a2a541bf8b069807169ca184bf5980648947aa84931e7d29ee73690d5214210248614a458dd613a24cccd871b2a3b2c769476b806639723a6c0590b4e451a378d03d0926414a178ca9b018e27aa16bc2d705e20b6478942d79e6a0b5c80946db91961c62342c74d1c7107ee09389aa833707ec4cc86070296066c306876b199212fc307868504fa192c152829f0db60e9c45989a31ca219940f881e903f215bc120854b197a57643e986f1086257ca36dc14b0c6e31ac9158ea1148a25dc96383cf0b462e7411a90af0f7e161c36d4a71849e0fea4ccc685033607ec3b584bb133212fc3b5814b054a3e6c4cb4999880617548c28ea3134e3362342c19b297a066c82794fb03f6066c3b5901f0162225a0cdc64f0d0a07ec2ec82a503360e9c6c88ea1079e48aa0cdc76b0336173436286b90c9a29ec2e9829f0296159c5388998972b39ec2498e7283371ae43268a7b0296159c362819a94f731ac1d387e91166059c8fc46858d0a53ea538c27f1cb63352342c6b9054e052c326856703f61b143b580bf03361a1408e8999203e3b34898419b8d724734187819b22664f224c5d0ed092a3d3a342d5fb1e42025c0e2854a83f707ec6f1876514e21fa445986a702ce1b4c6ff866b131609046f18a710eca07ec45981e9233205ac0f892a7074e1a149cd919719b2265a538c68503f60a946354a6394c629c453d834317e91a160fd8de3172a22cc3b286a70fd21b4c0b38dff131619ac12086a70fd21d9436988b302ce37fc4c5868529f644cc13b852719a6463c81d498b9b02262a69cd1fd1e492e565ca860f1bc636745ca4ce199c20b6c69c4b959bc607ec1528f751d764c4c6278507172a45ea7bad02f1f92390c81b8f75188b169c18a92f318893676aa98d818296188c3128d9c989f2d1c1c58b7c972b25bc58d8b9514910b163b2814b0d121a3c46e865483f7378c3b2863705a207ec1d387e911661a9c9538dcf057207c40f481f90da6064418084c12332100c6278b3b1b020b149c38527211e47fc2a692f3155936065248a4f14aa48a45164c4fa26607320fdcde31fde4fe46c88c4f03f60e8c99b83cf0d160b440a58d81120233d46ee8c610b46266a6c0cde31d463fba6b5c0a91b02535c6724c4f81520b446278d6b006e169c205941d19c13e6e7cd8654a3f70fbc1fa84c09fdf3fbc8fd87651bc6052c0acc1590da53fbe1528de3054e052c7f78f9b0eca19e434591fb0bf6482c4808ad11d4215bc495850d1dbe279c36a82150e01482e8fd8de3297a413a904c9fb13d60e044f44fbb86da3eea8fdcde302963e6caa951f98eca052c2b389aa9e2b2c5c5828b131e2a2a524f3c9e713d547ce256944ea12701f45244fd9a0d241f421f90889bc7176484982a51bc631ac6b282a51bc631ac32787650d7219340a585670ba6173439a85370dd653ec8198b3b019e4c2c80f4de3854a19340a5864f0d72159c36285d30b9a3f648e691f329f62b446f18de90df635e28f9c64d0c9e052c35c8567239a17342e986c51fb21d9429b86eb0a3a22728e6c6c5017e3354183827b1369335666a825ea1274a9c260437793ee27ac4fd837713d10d9e4fb89d113f60d9c4f44f2183964a920c1c1832125360e4f589d1071a27ea6becd831e4235f479451cb8a0e1c028d6c0b50871413e13e863720ae3ddc2c3904f173a08e2830c52708893d4e0fc8f52a09f1efc3b985c50b4e3f2a826c0b504013aee5be896f16953ae69908f769d673acc75c844b089a418275ccebb08923ae2821d37919a65422788c2df05ee3c4281dd043207611248265043a086418421e904ea32f195421180572bed45ee5a08fa116cd45d610389cc9e3f3c7c6ab8aae99a34dd46688374a2d307cc039514b853e47028a3d1f90b8944ce06b80cf121140ee820844320753ace8219041089e3aca7ecc14b11963f62890d1fb1491))) (q (ReplayFast.packedGroup 6 0x8c206847d0da213ac38687130c3e0aa48bd83a90d7a353425d8b4f0c6218cc8a7461f8046322c13e86bd1f8d11f6011840d097e13ac19f917a881b381423e86bd0d9e1b441a982d10046322c13c827d23b239a4154828107522944309857f081a382c1868c5b0e7a38a45fa915f0f7a44b46798f071f6e0a4c2a4938c881b11f413e82791916008c1a98ea51c0a316473482a907521b4416884eb02960cfc09b8fbd22b6479c7488cd90c3e357c693840c9cd3052c715c219123e0452702c02308fa1af43678ea50da20d4c1688c8b04f209f42938525097615246698e0505520ea452886131c560c346978f929c573164707944104ae0ffc7348cd902e6187a702cc5905a209f414e91b3022a38141298a5101d6336430fcead173a187a23ec6bd1d4a1b441a980231916052c13c827d1f8a38ac23e851b0a3207040a78f9109823dcc15483a91d223ef46af80bd02d13dce13e8fc69c573f141688e0b061a316c7838e290e7a2fd402c8c0f29ae169c2058c551b220a0491c82a888fb1c3430886bd0d9e052c13e82fd1f8e0aa41d486310e6a249c715847d097614546b9447d898211f428f4ea588060d4c645827904fa1b44211877d1ee60d4c64586d108461df425f8fc90046052c13c827d18b2149c439814d029e071c63282a907523a447528c52881b0ebc7d0840c9d3f3cd42208e9e948b31649f68a449f6f09e428e8cd318b20d4c0a5823f22b6095c0548fb7003e2eec1864fc98046052c3088609121e3f142018353191609e413e86d1097a3f242118fc705520ea4748840100de3f347de8f729f9b383c7b94fc98eba1c3431882a91f8f46cc91c4fbd838e3ef27dbc52710e6071c7db4fc5847e02a491c89bb05260aa27dec1c11f6f3e441004faba1ba102c7374fa5a15e43ac24990f89f270c347b98c5b1c522fd4711c40b1c4509563be82551bc13e4648f890d05513df66e88d909ee70b44705830d18b63dbe39e8f0729ae2fd279acfa509263eaa799cfc71f9a3f5ca768fc4877b0ef41e190aa9ba337a42498dd09def169c62a4e63874e316420091bf1d2244f419685ed151a080238dc14b0c22232c38d4e359efa402c17190709a434d5488d8ba58ce64de25c6cbc1174a2e3453591ab17d52b860a586111a4123865708acf13b6238456d4e2d895a42e270dcab509fa2f72690c71b0e7634826d8c6e31ee5303e32385910b0e430a587c32f15be303a33ec67d11e5212e5818b05161e2c4427a884a94f747748d3490b9c363dbc71a41dfa3b2404a011c02303be0874475467d9b6238b453d890b013e16443c440238da2077c3c9867d0046077c6458e631dee1d2c4b3c4bb1682293c5b58b6915422c345b181390ea2259a77bc14b04f209f430887610e361ce439d873f0dbe232c37289ab1b7216fc00f8e691cff12fc25d83fa9cd3532c74882a89cc719f401181df191609e413e82fd00a2398c7344e7198a60aa2734c767097e152c93581e705522d3ca5c8cd9065e46f415f8f3506f1398e33e802303be322c13c87610e361cec2a5926b03d60aa414c91bd084633645a7467d83be1e4c36881df04f2306c33e8023065e008c645827d2972580c6074c3d9352480a607cf85150a41b233ec02303be09f433e809708ee2c3233ec7610e361b8c39f8739061a510498584448047077c3c9802289e3440461e425d8a1e1434555402384f2008c33e8fef2035008e27881df191609e40118097176e11dc14186d1097e360412e94b917a61444559402389e2303c0118ae69c6b3e447cc4c3da16e123c8614c1b86ea59d41b94ae78a1a143c27a8ae68047303c1868e0f09e2077c645827919a60d4c36884bf097647649018c0d1676423c7e483152b361efc3b98c5904ae0ffc7e78023187a41ea609ce711825303e18684f103be322c60d86d1097e12ec6b98e81181e30646e2840b2159386e7de8fb71f25306e1868e0f09e2077c645827919a61b4425f84bb183615b49018ddb9676303a60dc3ff1676395a60cd1032176124c87e4c0f9dee4252278c1df0ec21c6c37184f128f255345db44f183be1d8438d86e309e21cfc39d8097176e12ec85c4c0d9cfe398c2478e6889e3077c3b0871b0dc60c3413e944109e12c8e2778bdc9637545c60d837d181929be2838be294bf2f7c2848ab48fdb0a6415447538fda1d4c1c5837d181d25d652f8a6f070229823f6c97517811c0e5be9205168d0a0e6699479050519f61a9902a85e314042878ab885070dd41b9867125790976af38f3283bf09f40ef911503aa0974308903b1c6a322c13c86cf0d7a1b44b0b8f0b0e761b7c90990a12c2e1b7c0a588cb06a61fb4529903683bf097481d8e3504f217ec19f8a3505063b5c7d08a4916922a6c09d87571ec2476c928861d10b6077c57887af036a0a741784283968e2a9c52a8b7b0a1e04ec3ac83af24920a0ca6194f11625097681d8e35029609e413e85fb067e09740ea870305f625a41d38c590bf629245a48b4b0a0208447b087290e02526c33e85c1160e1b3c6ed4ae5a1d243d424990ac8fdb3da40ea8327204a36d410c937916460aa2381c27d04ba075409b903b1c6a0cfc1d78969081b292458d85011725097681d8e35067e103460c8ed71f4229245a58a9b04ba0d4c583440d867e306420685011f422b9217dc33f14aa2df45bd8b47041e) (q (ReplayFast.packedGroup 6 0x33aa54cc14f02d20f22486c90d0cf90ad615a82f305b63c5a52fc72924bd0bc61788a5e94f7031c5494a79829e3cf253ac03700823862538c487187a0c3250dc3c91c1d26e68ec8c590b36556ca3e846c92cf033c06b802c92ab08fc054909e92272eac5dc837f156523ce1be8a9890972ef45fe8383159d03e6233846501f25372408c4ad090d1ac66238a7a8d5b1d2c83c8283176d19f60f981eb039919de4b58157118a049c19e443999a62e6c21c461fa746187ca378ad88c3f0e3c1c18c068b5320446098bfb06b60e1c40845338b522222290ca7506fa0e2c53c451b85ba3bf227fd0871caa3e0cacd907488c73ce45428efc81eb03d44aa43f5a78a15421dec37d15850dd687c90b3081639ea1b4cf8f08963a72197c2f71f710cb617b8db506dd0bee3998912852b1cc477140238d92008a0aac1551abd07661fa86ac8307120c8fe8ef325f9021630e861b15e9008e04286d103060cbc0118c8b04f209f435e82950d9e0cb427f83a307720a8c528846309760bec66c91c119b20e8c62c91d907f20ffc6f98013003e01ac546957d16b647f43e981d90e760dd41b4851710962c321b4c1d9258e303c1de8b8885f70e8c528833f23b2184c584851b0a42025c4b58d210382145cb22930b23c60da47bd82fa8a373fbc901847688c713fc15183b9065e060c14a832d004609e413e85fb0a4e2e14690836f1f710cb60c1832f2766008c389870d0c121bcc19781830d7a02143688c8b029609e413e85fb1a9a13fc1d583b90a36286c495845d08c6479c100832d0976499c28a83ff012e007400f8e0b03460d6c29094b9258e4d8c60782390f7a1f0c3ea880123d60e4c7d58c8d21510cb6389870d1256479c23186110c12537c26084ad07ee19dc196930720bd146e28d926719b2025c290c2f71611146e30a84eb0982336428d93070a420dbc7f7957520bd14865e88f61179d146e04b8b0908ee3fbc5e5812b096d13fe197818306b10cb604b851f0a420144492408583060cbc042829585360d62042c4bf03060cbc0118c8b04f209f436786bd0da212f41ac83a307720a8c0428423052a2f141ac83a312d634840e08057137203f422f832c86df38e4a2f432d8bf63ee47568e3928b90a56528814b04f2184438685191376286c98394df08c6417c14a42fb85f63e2471a8f81088241cc840959b1ca50bee7208f6b1d3e3cd424984411d4d0a564d68676810b1b3c35e8183065e0d641d183b90da2008c645827d012e01442118bc514a2052c13c827d0c2226ec50d851f08c6117447f83f1010a249464f42618b2a31ca0c1c2fb074e008c64582790da20dbc13085470976060c66c8cc71d220fe453889a683070cbc1b7829b04c212ec01185470a920a7417d86d1191609f40c1851724ce47645a784830d7a0a5430f829327190a562fd896b2b6e44f459e8b5716120e2c7fe4183865e0dbc14d82610976008c2a4829d05f61b441d38c8b04f209f42fd809700a21af414a8183065a3a447fe432d874e052c19f8291064e092c19684770402249427f42958a2a26ec1498295135a187c17b8bc884c30dbc14d82fb0da20cbc0118c8b04f209f419f84c10d9e146ca5c92c726c6303c33e8533258e2e740b78281074e0f24148829526ba07ec998835b04724744130467d99161b4496394b9065e0cfc04b85339b864c4a28dc2fb06de0a6c19f8e3c8793071c0e0820086df0d5401182fb06de13042a386d1065e13ac645827904fa17ec19f86bd055203fc7af94cb01da39fc66c83c90a36069428b867d2b76268c36a8b3d16ae42d4525451ba916328426085470a92052c04b818300a2319428d833d1fde187c4b3451b874e0c9c7d3879718cd0f2664582fb0da209f41b784c10552532c7af80ed1cfe3364011832f0bf6146c28a809705ee23ca1b7c4bb06aa1ac40b782fb0da20e9c1978023191609e413e82a919421b3c95883c9095a0dbc969809729fa148638689bb0a3e559c274436f84f2322c011832f05f61b4413e86cf25620f248e0935d095a0aa465086b1074e13ac299907f06de52e450d852120f1286e38689bb125618d21b7c33f0c3e0dba299cca1012e071c093853326464c1c62c43c989d60cfc66c8ba705063fbc1e4935d0e8640bc5dc8fa1179d0bee17d829b08060e9c1978023191609e419f86cf0d7a1b4425f84bd0846286c56b8e9126662d0c30f8fef0f2e0cf44d1816b28ad2d0e36883a7084612f404b81c1038e015c7314ad785260a4491b8d4d1c9e1f4a50dcc8b0da2008c17d84230d9e4ac425e84bf0536100c197814b04f20cfc308870d1b9a366412a863328ae004c00f816b02ae4b7c7f7861f26650bee197802309d6322c13c827d067e0d5436786bd0da212fc25e917b0552100c1d384eb0bf60cfc211948b23820cf47f7861f026e025c09392d326464c1c17d8fa114922d2c7428b4292d7005460f461f9e0e2fd4714873d0b4e303c4b543c98e1a19c4b05432f86ae0cba1decb9d26c60f3c79990ab077a4cc473090150242027c1e4447d84265302206ca1f13b60dfc50d432f88fa1b4420680231916052c13e833f065e187c62c8e2b05520ea456b8549169e3364a5c91e71f7a49145984ad789d645ea197c47d0da2103401184eb191609e42fd833f0c3e1494669832f29722b5c6088c272512301230fc33f1916) (ReplayFast.packedGroup 6 0xe9c35384bd02b2382420791cf08ee4c4a0acc14b0c9619441ac8de10d4e0e9c32784bf000e0cfc201842323820564337857d07de44ec989844519be0cb20acc3a7067a07c40b383731bea056488a901b161d056628e86e7065a4c4a01ec159007a052c2e881b707461da412081b70ed246640f481e704061f7401e952505360e8c0ac85d10b2a193c2e0827d04f217ec0a5830f060e38247078127252622cc62d83330c1232fc38d861509d6147c15084250c7a11545b39671154d0ccea3e8685177506de0ac85d10c9e00f40a582a9075206dc35f82418d663b820dbc1590c9e0aa41d485d10b2a00f413c85fb0806052c18783071c1206dc304875d197e4f1c38d83330c2a13ac25f8c671dbe3d8490a41b782b2193c15483a91be505660ac859b007a0b4413e840302961a441208651053e181c152864b1a6a168c0db841d081e382440e856f00260944b318e0b09fe44841b39057283a3dda1b3d407283a3d340bb8e76836f168c25f84bd0d161a441688403036e105c81391d30ade47f490b8743275a0194b3188f1005e0d9c0ea88d286d30da47d748d38cce2cec8ff941d211d0d9eaf993911d59090601e81590d2209041d18c34848300f40ac869105520ea461a415982960d9c120865102b10d9e673892f2c2d090613c803d060e0c3c0938241055212fc4998ce71c1209f40a58c5923b20d9c46982b926ca4de40f98e0f1efd234e183830f024e090425e8487097e100c4698b0f04ba376a469c307061e049c12084bd090e12fc6738d090cce2f04572466796624e1a1b3c307061e149c439847d1f22071c469825e848324cc67393f90ed22db46ba9198807b0d9c01e827902961b0435a8b5104820e8c8cc82a5186a29440f4870900361a243a188b3193e443a120c59b04f2052c522829f0c1e181c32582412b9e19ac8f686651ca233746358f1e86cf00f42fd84bf0d821ad45a88367148a0a6c7dc436784fa09e42fd860f0c96090433391ed0cca22f40f681cd1e2a0d9a5a8c03d0d6a1b043629253012e347cae68a45053e06da522c14b15aa0aa430487091add1e161f791e0807b00f4303814b0c1a19443278cc8836f108c8e0819a807b17ec01e876905361e143ee809719223ee201ec5fb02960aa401e86090c221d7466485c1082a12fc9bb8c1f036e290a01ec03d148a324413e81d505520ea413c84bf05e22d446f9c6cb0d723d125a8cb51083a103c6054b518d5a4212522c03d04fa09e470491d918b2052c04b9115148a36d4ad48c6b16a129166b893790b2a339a01ec4eb055209f413c85fb0806052c25e84bf0a4e14744398d0d1be632449a1931318d656a47f78a450b3a00f26f9c8730a3a13ac8ec85fb0806052c70492031b6a29147b3803d8b2a00f26f1cb05162e0e045834c11858630422f3c5870bcd35a69658ead247a157cade4c478ff20d3261ad58d0d821ad45284c31809e538a605d0cb1cea3ebcacd90f09783580c4638c0b176713bc2838c30918f140427a850d186900f63238c47007a08dc3df87730a9a171c30c8f61118d24be30487132541231e5088a6b041a2fb45e08bb30ea6231a060c0c100ee24ba67cd373192124360a5890c95af142456b4ce1a286410a66eccdd19c1333e092957c855b065c15648f186a623c20ecc62f03b132ee1d18d68996f03549724c7d846632ea190c39d0641251e1178cf891cb19ac65b46e9840e4a72160c6e90581235e1178c7c8c5b1ccc66744f78c5a251a16dc2db11ad12ce3ae8ea8856f0adc84243d387a612cc27b4333866623926d2cc91220a3d9a6cecf5319f935c66d2937891cb0af46b8833b11de23926ccc3f1173500f67c7803d1f6906c60d892689aa73e845354d37824612da199c293066534867a9833899d74d4c7484c9f85960b2409791f0991b1d8428a956c99174c8475e4be79b3a4134adb4b2397ce2c8c5ef403d9d3a3eb4662803d29a931ee2b686ab285931ce24994ce98cf4544378c6f120b5311e8578fb11f4a2a12390c23f01521c82613c7311bc5307e60f8f0505d60bbc7c14bad9f5e43d477395ed21d1115629f885b10522eb422a4c238a12354a60fcf051a6e3dda606cda506f12efe6068e80976b393472284931c950b5e16b9038975b031c53d8c7b15512b5e2898ad6849f093c570d2910045093e25f824e88cb1024865424f80464a44011824f05520ea42ce86cf0d7a2944309419387de18bc23240bd832602f2127c24f055111f69bc9438849f182413c827d0296008c2ce83a90eba243c23e82fb2c2e1c6c37186e5010e12f4127925d103a103c0ea8015002e2b845d68225034605c4611447d80461674304814b121e0ea44dd86330c2a13ac2fd833f1d362ed45bd847d168d2e8e5f48bbf174629a48d58b8a97f72fec24e848f1e910246032809081f344f48e080f8982703d447f87d29823444401643cb8796303e01c803f1d390f2e77e803b1d1506c60d883ca980f3bf47d684971f6930165fd90e9092e3d2a5fdcf5121de124487a4bcbab3643e25e2ce731f5a4324acd90ea9757005c9474647981e191c7cc85831f29137625884af09b92e6e07a846a97130e941634b858cba0b8c5add3e9046d26c64d881cc9687015c73f4af5806a01fa56ccf391e9a102c7104ad789fa30d20d8c1b103663a2a31ec9f70c7a27e2561c46b1886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24e42f986da9c831b44916827f018602dc0fa93430cfa075469bd3f71be617040a5962b05524c64136828b051e32fc67e8e1f0b6231ac67c846d22fa541205bd3f71be61a441878d3728e609fc3ae95251a8e1aec05b82a90b62498a0fac1f523d138663ae814b1c3138d601485709c57052c0438d069c3f1c4438586651ddd386604383c500521c6270bc0d7103937ce2ec8df29c230a7c9494e0d8296245a6f9cdf31c0b183c0a58e169beb030c05987d29be74fd430786c70ebd25f613b8d1c8ebf1d7c8ca897d0e9218a4a5586270c4a2e448d182a70392070c8228979033525f6153814b1bb6176448b85cd012a34040cd86b312f9376e3af86549baf075413f896b04e9372e2c6904a9b470f541eb85612115367e26d910c9a7f16644ca4bed99160802569c5b9174d0d3e2c882ef069d053e0a78050931b0f0c4c64991831249824bec23f015208bc95d4945854e0252450c4270f1a20b493a47f790be078c939474b82be0d0c88344298ea218049c944218c36251220cc0e122f210a43c643f7a98220343ca883522da0412010c02108323b2c2108021083226448dc83f70126011c15395030b2e09849dd810f05460c3c6d1442180420a748314337a8260cdc335857c873f42ac2268ee4804310848ea82a7243a044c087829d12fa09d41d2839f00561b149dd91c725320a8c36880e71c2a008408685c129f63474982889d234656e423593411a360bbc30a8c7911da4d0c1878e89270231ac3de8311225a228463592a706221d2c3fb497d854e108490e839f0056043c13f48a19e0e017c5f68e1e8fef0a9c3fb8b151a7e2a521cfc4210d961ae436286d123aa4eec086810f073e367c2358ad30e9222840b2930b099a25f42608ba70546368e63594fa9b3f043c9dd839f054e108490e91d51cb10e7e15384210d8a1b440738021021a165415191e1073e0e9c5cf8c6b1ac90e7e1538421243a475421b810f0c921ae49dd839e9b33021c6804d6d8bc2099a6b1ce891d0d32c615180068fef1fdc5de4541842205ec3d1885d0a8212a43ab8b7e8fef34e439e87f722bd325ea4688b48487372c1218c9696b716445ad4c85990a35b4a1584471ac51a963528cb0819300eca5780c89b0f42c48518443215935d622496289adf27945218aeb16262c54584807d12c10ebe76f83ae9ad757341544d6992a657aa61dcc3b18b50b961728f1a9a9312d40b84d378c1e008a0ecc1d90dd52e8e0148ae0836b081c06381b4816f0a7405b907e971b2d247d08b7a91a70a9c4698b8d09de2e8a69ac21903a605340a788f695bb13eca408adc99ff1d74a39904f1a01337625f92c8878b08641e24ca38b3a008a2dac5b52351301673d90f9081243425fdcbfb180905c603781709707102476a48d3854e234c1538b8d1f4229845c182112c65322e2588d888cdf19bc7dd85369903169c1244c75a1ca171a2b8d21d0ae21654324929b121e26ea47bc8f70791313e5e9860117a117de14e85f6984f1b94566c7610e31244e49583fe877b244c5668389077930660a585a10db53036a6d8f8e830738440c14bed99461134869849321ad2fae36086b514a2233c61a862f0e1222ba497c313163122ee38a892e8bef425c13f43718dca340205bc0b7117617dc1b84bc3888e43722b8c5710ad2176a5e0d5c322c12cd659a8aa0977708bc038802c975b052c6064b898c6a4afa5a8cac928792cc6820869f1e4d2c3e0a588cb2c2d2b7e5e1922317d52b5e61384b6959b51ac5664a83880e3d0a4c9ce7b1c620b8c71f48df98ea237a26ac4d520a1136e66382991d22513a05cc1310172136c4c94a6f948a3efc2c48fc0948b161c2c185811f85234e5e18fa117d50b6e2f082da917b0bdc989451b96aa18045ab42b5856a3db428d8f8289e315d427846738aea19cc1068a2490e72dec3008b7c8e3727e430089fa826b07e409a80f48d8708148ba44e989d245a499e4685960e488c58945cf8b9e1752339c57509e22a0a323c20d10a5060e7338e5f088e38320aac18302a918f674e8eed05f23a2a318cc8b1d2d13c610a8d9e89cb2e2464044e38a3a21cc41f84ad24c9119e27284e288ab29446c3443988ee05621e9c013003e36621b3c491207d0cf600d890f0c610cce2078466865f1a9c69042b7989e2c4a0e6cad707a506de0ab93cd1a6d05660ac8bdf0a1a2fb20acc50114dd00f6afd8f20805300f4364803d00520a940118e09053617ec1ab84bf065d00a601e86c902b20b4401e824f0c9e192c307829f0c1a1944003827d0806052c35e83530052382440e840f061a382c00982510ade461c6d186730cde22f40f68d6b039a2cea014c4bf097a056401e82d1049e193c325860f053e001c13e8423238200a417e8487036e07545db8adf175906de25f85270a3a21cc0e681ed036e3532014c4bf097a00f435e82d1049e193c325865104fa100c01482b714e236446eb86c2856f00f4127864f097e181c307863704fa09e4201833319a6591421c8ecf056d0cce323866712162e748af87bf0ee61534120c4f1183100a601e824f053e193c21191c105a2192c307865104fa100c293851d218200a453892ef1b2236fc36140298c9e00a40dbc4d3080635a2014c97b19fe35246f48f7d005233d20acc03d049e193c32586070c1e0a7c3068651067e09f413c8359097e) (ReplayFast.packedGroup 6 0x4e4a084109854604220b8c50d290904260a581090226043c14e808b011212fc19f810d00420a9c20b841d02e231ac1d386a7135e00b444e85f90a4e1d7480386890d1e1c2c8f0827f052e09bc99187e8857b0af463d41718212008425e841d082e022c04484bf021e15040b8833f1a324e522a0c113021e04342a093e508d64e922a0c10f021a1504345869323c24e922a0c14d005a044c0878f5b067e0084086893327f223dc53c8307057a0cc413f96010ade44a20aac73b1df104260a5827918e2022c04484bf067e044c0868021054e05548ec81090afe166c673893327f2150488f8c6b18be30444d1454182960cfc087811300ea0b446688307061e538c0938c7d026e06947ad88f7013213ac0ae8785054e44842a087028f0b03fc64a8f828213052c0458089097e043c08682a70c264fb42f5881d088a53f4293883f017a04220aac14b04f231c419f810f021a022c01082a70c12184445d9277119e12f434886890e121e140aa8d9d18d531c60a5829d067e008415392970ac215ac215c42b0c252f2e183830f29c60cc447b8f5a89cb27945898b15186e2baa195c731065613925e0c65b27e52e260148b458d2211b468c4ad78eba4262569c0bf2cad2b0e07f88e900a62292000c62102ee0002543c591006a31c2000d16f000129be01494c6948b00a404a49a18b0e0c5420489a093631a9c803415b8042056a4d2c8811891263e4c7838f071a2c1a4c7ca9507162a6a4a3c6a9122524e63ed88010729234e04383ed127253ac46983ed02d2021c898901f0a321c2c8c791bb0c563594457493982d20fb482c48e5a4f62302469c1690ed7014425b90068d333c448048f288bf325ac7f543ed8bf20fb4b158c6a8bf30fb40b4805102961d7435386d30d1e1a242fc86e50dc21c2c465876b049a1a644b58db522ae035c6eb476b8d4e1d7e899911511651a6604392190ebe35aa2fcc0510eba1a9c36986890d1e05a48ca83a707da021c0a592670a6e237447788ff0bf2130434c90bd260e1dacad48dff003e53723f6c0d5150d1dae198827f01ae033c8ab46998d4e0e9c89988b303e207a40fc816b136237522fcc4bd178247cc56943ed82d2014468c43af83360aa20fac0f507d905a61d7816923aa025415695b704f24c1c14e827d1c2a183c04380232c56182430885fb0296499c0fa80471b8e024c6ce806300ce17e49dc8ad7098117e663582c7221e234a215c75d263649da1d7c60f075e021c02880232c560cf6304861102961d7493b8709067a0aa21d7c21901aa0ebc7b48114875f183c043805100460a3e0a588ba83eb183c04380510046052c45d921882e308640458089124505a601480d502d21c5447e41698296014430886090c1e021c0119276810f021c7048087252200a406a94f70789021e04381690b3e385a0b4c169010e167c0a581d5268607d440e87110e1609fc00a801702e20a3c138936d0afa1d0c34886c925fd0a3e0fa81d50e2209fc0b8870b029622bc477945082e319ac332936d051e51420b4d253010f1c7c2fc925d0ac6013c215827f28e601446ed816903f207fc059936d024e23dc04341698e3e17e402781c702d20e8c336952502ad05a6a39871f085609fc0288ddb231a17e492e85652426013c0e081c702d205c4ae0811482e3052c68a82a90cda080498c826b02ae231412f41698382071c09b80510296499c19f8007022a33b4154866d040209ac0b488c502e24ccc34c83af178a25a45a245f985ee51cc215867d0e3e09fc2fc87d303ea46343f6876b081e25fa3f6c75d217226f425e801707ad1dae02887ed08561bcc0d295c10ed51fb65378a450b1a43da3b5c4ff178a1dac3f68e211c2639ec3bc8e7888571c7c8c680510de606940e58e17259245642bf840f2b820bdc25e8483178a1dac3f68e21085639ea3f6c03522be1f0c43594b1179643423b5cfb51c621dac77e45758aea0eda146cd91193633d46e8898f1bd10146028827d051917de56191a4851b1b1414645f384ee1fb225bc7312c790a36146846d82963662146c0510e3e070c0e480d51be634540e580cf01ae499c680873908da0aa41468291128d11b6028871f039637cc93380d505ee13ac14d95251add0a36368830f121231ac45e4087851a021a136cd1515f1014602885950b2e46349fb8595016f56ac13f4087816657fc154405180a237cc0a5875d010e1824487826d0052176c0738d150b5e1b8c05b426d9be60084676814b010e18244878df30432008414e82ad00a202dc2b691c9171102de304814b24ce249c47d9213127e16c44dd84c1222a12da043c75d00a2052c13f808704da02dc10c829d08da1a44344943512d602842f983a504e21b9477745f38d8e3bd413a911f190a17ca236cd010dca1b84059811484db58ac14d95250d8e25ac68095ff0dc209d205bcdf31a2a09fc9fb814b05524c64136828b051e243c39a85b1016e1a4436388e51c3e447c75940b784fe0a343ae9195018611b2043cdf30042345402880470042052c05b8d010e3e021c0e381c1134902de02880210d22347a028d3f71be60754916867d268607d405b80510042540c71a827f018611b43638d3688db51cc2368d1c80a307d40ea8df300a21824afc8e190ae101469fb80510eba07d49a1867d029609fc720821920fe32dc7f590e30bee)) (q (ReplayFast.packedGroup 6 0x23dc6ab428d84f64d1c08e427b84f601d4676827b00ea46cc3a48737005254b213dc11d18c2022420f826d00523a8a136c0891a2907b61c18a18823b0a346ee811d1b2233d462280a8823b318408e827903da2e7c6b241ed83da0cfc07f83a9051a0474054823f074609ec1368305223d09b6136802926b109b69fc826d1c1d09ee19f83a9023a0a341d283a727f219ac1678029175507b6146833f023a0e943a4873703da0e9c3a2827b017e0ebc9fc93df0cd61a4488b938d0abd0ebe14685ef0f9d0ea6054823f07520e8c1d747cf874e0e8c4f345ef867e4fe419f83a7074631ac65185ee84f70cfc13d93f88487016401b85850b4e102c63a411d823a36441d283a9048609ea2f7cc4b18a231341ae80a9074a0e9c497427b99ca17ba08ec28d1b2202a43e7827b19ea047402181ff191232946418ca9195a09fc17a85a70cba096c5658cfa8f9f36441d283a9048702fc3e7942904850a361468cf487b717b4afc428d99d20e941d4828d1a3e193c1ed428d851a31825cfc3a3000d0a3636886c5074e0e9467c8ce91a422c345cf83070cae4fc41464d21874e0e9467c80a9047e01d40cd8d910b260ea41d183cf2bc252da68fc3a90746008415446698cd24f42674c0bf19cb07fc08e4cdba816336a668c5b31b4d332e2cd88dd115d32de2568ce8995f1d648084ca381120c141368ff099370b649e14c9580ca37e404490fe99170a9c52b4c7b895a31ea061c4cd01853216a398dda98f74bbc012956098e33fdc8484c69841a08444ef4c478eae4d9a608cec9035a41a25fcc4031d950236044808c97970a9c0114a83950638825d9c7d50fce19740c740e5877e039241fd1c12526108a019c83f1dfa00cc7184a51810a525a4c8c61d0511250e1a988b2919f15f44658a510e391dbe866958f1dd243e43b78f4d219a103ca85476f889e029c3b790cd21e243ac20791b107a91dbe3bc908687d746c440e8015002e41ba16dc58d277a210207ac58d05b502d605a80f5086d04663de87c30ee221ac1f585550df1029e4a190dd087e42bc5d98fb121ba4fec0268ddd21f24b24ae091590806103c0538f4d03964f2466781231321029e73b90cd00b600d42c6822707822ea482b81470f7a1f543b882771ffe029c6b6876f06b6045c08c88cf204212941679177064e3f9a5e1c311188d1e6617687989767437422190f0972f07246458ce2932327546d4494397863ba2045c14b01150d7e1e1835e90d313e44c8481981f6367a1bdc3a506f51eee2808bb28e2f1d8438b44a98a0612a2195c741065501a6034953e87db0cfc1f64673879a358a0ccc199217d13c6339853b09e11b0e10586c28c8b008404a45fd8c1a328a263c81910b246d48ef84ef186e217c437875727561dec9ee912b0bfa18743228581111e08a42d387d70f96037c4a18d23074214ac43088690d36111c42884c707861eea1b2c1c503fe2fe2190c365064125362cb894c970b332c89b4469874e11a233bd4131a41095611782548033006433b432d85a20cb24c5c44d13152e0e1d28f2c94f316445c246db82961b6a514c5971e7522160f993408f5b3b3474947178dc61c5a254c21109511ca60708189084e06d43d6882d10a21164394888493733ec47b88f9c92eb2bac54a8a43162a2c4c30e8205292d23de4c78b4b162e0e2455548eda87e290a31ac5d1195d17a62f48634919f045c08d91fd21d522deaab87c8907f00d401f8e208f930d5c15447858f0a3ec42c28f8e8f0b161c2c990ae832718bc18f819301291aa67098b831dd107660ec86a88a4314844ba4719a8ea36b4030806319c51a4e11f80a9280a01a40368ce28d17384c73084411cdd136e6638e912a32136a1afc22d06bd18e60e5871e8adf4c0ca5587348ad71ce43a088ae876702c401641ff83fe1cfc39b83b301aa09f438c855f874a0e8c59d8d78876734541d9873704fa3a521d9c0a9047e056c8a086d1033507fe1d986c5015208fc3a481ff0e6e0e8c2f9827d0ca90ece1d98db30d8a1d1447a82d101fe02a41d283a301aa2cec087925319ca35046288639296d0ece06a809684db09b408783b284db09b404a802904fe07140df89790e6e1d24a968d1484db09e413b826d24a622721d9c26d24a60a9c44e826d008e022404980671ed2052c46989b904da022410c81d3032e475492983b284db494c0a580470382071c2af826d0112385404991d511da019c3a485ef1b222e6c46993a50b364fb46df455f82960a9c04a902715f20ea41d2802904fe09d42b18573116d15060448028865f1d443ac839285e31f2469142979452488c50f419f89de13ec5be4109a1e239d47d78c3f2159022665884030042043c08480891eee3f2c75b90570b0e157c6de419da0b23adc819905b1e461de4829408b98d247c2044c0890ada0a7494b408981160424087829d252e15840448279103a53ea044c10f02260a749d6822f01160674197827f011204344d7802d097a4a5c2b58561043e0a5c25f94d90212067c0ab85f905e2107497b8d3926de573a0cfc021054e373c9f6419d811608bc0448113021a043c14e93ad135e00b494b856b29b24ebc01083310402067462f8dcf1796067c4574297853a022c0448113021a4eb44d7929705a253649d7810902ae107464888af2b9e1c2c3849130827304e45cb8a948273) (q (ReplayFast.packedGroup 6 0x16fe98185bf00912eae2d794c691ab2ef45068be114ce23545d04b9f94122f1c5dc8db717a12e76755844d1fd1233e0f984d5151a15cc8f040498092233a5cbc049199518d60248634968701245cb468780921a1a2b5c0490ad52be60248eda8adf01242b7471980921c623f6c0490fd92b2e0248b42955f012469a4a99809233fa489c049122529c60248d68948b01247474571809215c2514c04917d519be024866e88ab012422a4a1b8092411250cc0491e2527ce0248c3489bb012426e49d580922a624dec049187926ee0248a1a936f012471649b5809229c21e4c049079126ce0248e6c83f701240fd49ad8092338a068c04901a126ae0248f44929b01244a649a98092317a4d3c04915f1261e0248a2892f701249854979809244922fac0490be9256e0248d8892a701249914947809232aa4a1c049242117c602485f09263012495f492b80924c5235bc0490d6d242e0248d4c920301246f648c7809232fa45bc04913a922be0248bf680af012402b4863809225e23cec04912551e2e02488ae8e6b012455746e7809226f2366c04913751ac602489b68d2f01244da467d809226ca33bc049135919b602489aa815b01240564667809226a2332c0490cc9194602489a68c1b01243664607809231e20a8c04902a116be02485ae8bf301244c345378092254a278c049126113660248734896b012434b43f7809219b21ecc0490a6d0806024820087970a4ca2542dd8092362a12ac8e304a909061208bb726b20dd45df840b205a2b92157c04917d9076602481bf200a071402b41c7809250dc4d441c1a3321b2438f419f841a4b320c6cc9f243d04768e094dd2ad503f6109861b01c20fdc46040b58f76067c5ba409d809250d407e89b680f30b7416f8f50805f0a9c5224019809201e410e865125b60a9c014860d07aa09f4693864b053e193c3078607054a02540c68137038202d42fc94352b6e006407e83c9197a057466c899716ae2cf45258755023900660249435054e02543c2814b0c6e03e4b0d819b128e0d6439c895b0032168c01792cb1d5a02742e140b5809201e496d818d03820a9c0148095043a194430683d504fa349c14f864f0c1e181c0a5863705a2053c0a681d903f202d40e3804912861fcc35841d9809206340a6827d054e00a404a860d00f20f540a782d125b6070410e86511a4e192c14f864f04f2183c0a583c903b2357cadb8b9b003a352425a946901a1076602482a7012a052c31b8f53038f37b450c418d80920a9c014809500f20874328860d07aa09f4693864b0c9e183c2fd814b054a4d0c33e90e3248a2f9cab8818d1c4e2404351938c831b01244d582b5031a2f342858bd317721e745e3418d9bc652e203cc29f0c9e183c1538029054a02544978079031a0f64a5c92c715b2336417991c103360cfc989418d809209f403c892f054e00a4328864b053e183c0a582a51c4e24040c68b57167a2d4c1af895107020cfc91596631659063615380950c9e33648e0819b0d920f2c168864f0f0a0a9c04a92c722be1efc3b987c50f3633648e08ad9266252e42d181d506ea1e2c0cd82d10f0a0a9c31b88b7143231ec8754079809224bc15382a509e200a404a86510c960a7c327860f0c1a181c0a5818d03d2071c157814d09b2336426091c1095a250c0cd8079067e0c0c0ec9333118e2b9226cc0490c0e1834153814b121e25ec36a86510c9609f430780290bf62d5c5a98b4f23961114283867913e62b92157c2a7012a0abc1ecc99706bf50345ab850716a50abea5c92c719b247040cd833f0d924c4c17a8374831b0124303860d0c1e09e413e829f054e00a404a892f06be0abc0e086510c96193c0a582a5121e33244bd84c1203a147466f84d30dce06340fd8f8706b10636024892f054e00a404a829f04fa18340a5818d029e0d4c6098ded00f10abe02481c10ca2192c0a58fe10cca1474157890f029e0c0c4bd819b09a619dc6f6435f84fa07541ec81d280f30124328864b0c9e09f430782a700521834303814b054a18dc0d28095125e1e140cd835905a2243c4bd8a1902e6218caf7843319c2026401285a303aa13644d983030cce242cb348bbf0482400c5ce92f50f12102c03c87bd202a0d7c8554a198f0a4b2c756923d173a300c11a492f854e00a430683d487b30a9c014860d07b2181c88981bf08891ffe81394828f9f081497047a7809219348fc47498b0e3bda3a2cc9127be237a39fd5a92a5d0b0e00b82c322ad064602484ad0321153e3fe88010faa1f0c11b82350a9e000c133473785e600fc3ff45ef85a23f6460691a305e617bc85890a31e72110ca1d90ac8bdf10f4a1d8f47087e3d3a21ecd7521be10f487945db8c4e4ddc77f455f91224f8a20fc40728a510462cc85b10822176a1d7c0c715390ea61499292874f2f2c01443a5841a1e9c6f843a391f624ca178c5a705e10a3631982a884f7309413f426d827e290a054c0490e2a30d2024c049015107fe1ec856527a1047699c8c6c815302a41eb811c8093012408e81ff01521d2439b92910ca9012608e8049009a33b20ffc11d27ea02a667a80a908360472054c3a305a20a34751827b03fe100c1368c410152345407f94d71bfa52d4637426d851a3a8c13643a3851a09ec1d1811d0e7e1cdc6fd43a384f60a3475183a707464ed468a8c6b01aa) (ReplayFast.packedGroup 6 0x141c29a45318eba123c785450989862c445898b1515d6246c54a8509127a256442c885f13ca46d44378531162e1b8c3ae82a3160e4c4c342852f116a0cfc63585c11346334c4d8825b120a3b12298cb1516262bac30e8a950416172a261cb151626130c277853d0aae2c5c36b85308aaf2c4c5758a9512b2279430e875d05461a142978f610dca17eca52453d96262c543ab84ef0a7a217c4378aeb0c3a14d458b875d091e3d844b285fb0b8212dc6949007160a0cfc3bd93130546279229acb1515d6187448345318a0e180454a8ec7127a263c42f829b10de25b4575452f9b0214bc54d8383165514be1c488f28a5b1d0c8d3452b95b24b1c17994b8895f052c46e40278502009c477448f8d92234a23fc11b2299008e011864688f7008c429432180460c8223ac023238911ce0119308885f008caed43e580461eaa0f2c02303c90f8e011877687a3008c3c3436580461cb216dc02310cd0b5648286b6858b1074a8541f5861e2554484414984fa0b12090c709172d045e3698ce70d4e4cd2075c5970cca15f2011c3e3024236bc1b283e519ee377c6b3842f1b26102c07580231ba612340a44023885e364c0118669196e333408b849b27b103ae6ef8365085e364c2058cf70b0e0f946b380eb004607d46e984ad0cd232dc2438ccd022e237c0bb8001229a03fc0d28da883eb0f4466682db05aa2ab4a0a81f4885f03ac011804d081e4b621f2c6c900450d961b28c6287a31254907889486cb0d94033853501d50d960908dae823304649ac41498b0a00dc1e8953d103504861b28d930242318c0a4840502b6377a0a4c1490ee221c41b28d9307c64f4c6ef43e38d8a008a090c02302420d946c983e50ee221c420393d282930d940a48d9286cb008c9fd80ea85b703ac0118d4b1bb20a56180943a8293310401181218d8a377a075cc9d052a0d940758dd302920b6c6bd8023199a3f846a582950a5a14bc090866308f621043e380230d8a1b246ef8d6705a6280c67b4149993a0a540a48365889a37920a4c1491ba603ae14a83cd01d60a540118c9d06ca11046e043658bda346c01295ea8293327414a8023092a11d43ba8817089a37942cd82db0e2a11046e093ed054e00a43278ddf112a05246318daf22ba4124af9878a85b70a541e680ea852b008c6c9859f15820a546c980232796318c66693f72b1e33dc6ef8daf0b0e016c5d486c91acd0a5601192531b2507d63318121271104b62f584b48233018c030836480470a540118deb1bca32742c48119025a07d46e982db1b26127ca308ccc85b737ac14a8c9d009a442c1eb859919ee377c1f182db19990f8e29895c1081e318c6d785592a910b6e14a8c9d025a04646f580231bca16240fa94611ba507d624984971b26333402692c92b82103c0e5840319ee318c6d7805b288245ca096c0231bca37ac0968dd308e620e4446865b19ee227c6bd412d82320a5464e82db1b260134298852d0a5e14ac1f5881d07ae15a40968c2b185e30b423f81f4825b0b6c6c98119052a3274298852f025a12ec614412da2b201341eb84b9098a47f461a84d1025a088430342db823237ac0118de5052a327467b82db1ba610bc1f1843f1b82500c2b98d2a885f10fc6e084cd237631ec19a42db808611cc16d82f51af50f8e0d281cb199a35ec37d88571a961fec21f8dc08233008c6f28dd9023211246c941199bb2008c6f28deb052a3274298852f009a0f8c666881d07ae33dc2cc82f91bbe57042078c631b5e552402d811887c7376421780231bca37ac8a08ddf091e0f8c6e9448f8a5e11cc41d95c10136207c631840f27ae36ba217c0231bca37ac2478499093a374c6c98ccd07c733dc1f195c118c50f8e8a08ddf006a542c201840f1b5e0f8c2e4882305a2522214ac0231bca0a542278dd883ff103c0ff42958046379414a844d1b250a5614a8dd307d6111c6e04295889a364c9fb95c11bbe026c6318cf70806103c18a85571b5d090e33389bd242612bc26783d8804709f464e8d7b1bd6008c1218029252233dc2f287bd107209e40148d93052a1104239852d1a5a374c6e08283099a1fec604835d1a950a564138771092634b46e9842f1b8217b468d8c7b22ba36bc1f28c62848700a413e929101d732746ec844b1b25008e13e8deb004632740758dc10882364a011cdeb04fa008c075c27901fe32746968cf71af6027c2c881ef1c123332011c5ed01d609f414e82a700462dbc13e8279188a0a5407f864504850a5613c80ff04fa090c2f682a704fa14b4295802b0c920a543ae961717961b8ca658b748487090c67b4c4599ee17b40758279054e03fc13e8b6f0ae2090e6f58591193a34b46bd8d93183e377c04f81ef199a350c6d791c11a2e090c6888c6296df14bc29580891ebe12f45b74c41880a0f8a1f2c5310a5e016c20383e483170c4c16a818a987b0c3418783530d0d30d624191fd0a2e36a2612d5a918d5304e5ce8fd491eb22ec348829511e9131626284829807029c87b4bf78baa45aa58dcb1b177a2ebc1c08be297db336404d926c97d750c441b47d38e7657cc3e94be78426544a503c05707f507b64ec81ed140d2f464079514830301f4106885d10be1e8c0b6818103c6067a392c4250e4929ce14e8af686832f44539834114cd2f461a3834517412f2e1ec86e312552efe4c891b7195d)))) (q (q (ReplayFast.packedGroup 6 0x1c7c15780ad2c2200b403980f306521e4c163432985524b6c163c43918150abe38f814b067e07ac10e81c5043601cc186896728f206645fd916280d304a4055814d0342013441e93eb033a442c9a381530ac21c7c03482af043a0714186947909fe2fec6058c8f0f7630ca157c201130206fc15742c581aa0682157cd2f06190536026883d029a57040a9414d983e06849f5804d033a0c3c70482c52a16072c31c81c5029a02ac20189a501aa09dc60587bb055e1c84439854b0f261ccc73842afa19e3ecc87b8fd31cf10a861638ba50595068602693eb033a09f496495c1107a02ac094871f097e07346054153825202ac96493eb009a06740a981a1051b0dbc8708c1e8343302c25f8b2282a702ac9648153097a13120a9c0ab2216158c8c792c90252054c677833305ee2fec5ee8bd5271e2f7459184fb24ce2f8a0a9c09702524d1c055815305ee2fec70d840921e5054e8858565098a12242588da9026222da094c0ab259204a425f851e826b0bdc7da8efd1f663e0c83b8fac82534b2405584bf010e1472092c6fb0e6d02ae09480d5024a04a48ac9347009a20f496493eb033a054c05581f904ee04d40d0829f2c361fb400f84bd23f9068613b813519a60cb428c8517039613ac05f84bd09fe121c18684e50536378a09accd3065a146428b87b50baa036c27580bf19ce13fc19f813505362e341bb8c470e0504d627580bf0f921392055c04d024a054c055812904ee334c28c81c30a2e072c88585690ac6456441e84eb27d602fc0ce83cd084a57cc21b83eb08c204d40d082c91346562c3a784ff11f21d4a0d0c90b061d054e0d081250252072c026883d22b2072413b8cd3135a0a845a1910b0ad24fac3da815305190a86187830d12f20ca4167428d819e23141ac8ce6834306848858563033a02c421b91930d2906860928129135a013413b8cd30a2e07240e5910b0ad2158c8ac883d09d64fac05f819d02a602c421b88c5054a0a6c235868720ce11dc2724153824a45640948b43009a09dc66985170392072c9a3883d09d64fac3da872f0baa0cb40a9830d08b61a1a0a9c0bf05361392094c125221615a48ac9347009a20f49648129280a0364aae89250156054c15784bf0541054e2a4852728e612dc65d8224825301340928129221615a42b1856122b24d1c41e93eb033a03fc153810b02220a340a981f1110a2a3426884d703420a7415184e904a62b24a7089a908ee242c19c8681096e41e479b4153824a456445b804d025209dc8858569107a044408580cd0546334c462868702a50a36088810b12f25614151815388ee0c34297866e8253054c6679547024622da092c04d051a04a40a98123024a0f4e45b8da882530a3492e85690aca4fac0ce92c91c12494c0268639019e0f4c9018129094a12e49b882d1087243cc73a90f121963ebca11894a8873405c5be850d16cd0f4e0cb8d0908ce1cbc39d8d5d07a631f4802836f0eed0a36964827d04ee334c146810b0222035406682a327d601340ce910b107a158c2b2871f09ce10e42a5872f0e6613842358436887330f483c89a90872395a273c565097a256a146c27719a6052c96493eb009a067414685f7280a03646d489251eae139c055926f0ce220f48fe82af097208941dc832d29c63dd460545f7a5920674146827719a64fac0268ae9261a565c946872f0e7619c441e832d097a302c4da8158851b0674058955d188633bc0e8821b24aa158c21b85f723260a323bbc1591815102684290e91f5e43d432d877a87ff10247a6419d881e4a441ff819d21da103c04d43ff881e12b46d1419d881e4cec20783d50ac20f5c00983ff095a026cac790ef081e026c1ea856107ae004c1ff84ad2106103c04d950b07aa15841eb801307fe12b47a4958f081e4b2404d950b07aa15841eb801307fe12b47d68e0b22ce1f0c40086fb0eee479c00b80150aca15fc4bf85fb1dca111c0d690d90e6e0e5ca23845d06b60eac22790e90fa6242c0ce830f0d011dee44f88930f8e475c0a38e248eef0be417a8f308dd70b444b14681859a3092337c8ed1e5d194e52a8a4f12d22922326ca590c02295a2b3ce8b1e7211347a7453d8fca0d92139c70f07b103ae35985f101d507d6326865302960cfc2e685d30d02159c0fa829f04e614f4326814b0ace194c39a8cb30f4d09ce19f82a5053e50b463541f58c9a052c34085670ca60f642e985cd067e1ddc14f81f51ca209cc97541f58b9a0cfc1f6864f0ca619342e9868102960f6437587770cde0a7c8d38013003a193c13f86c503e919be3f4866f226609fa3bbc681067e0a9c2ec80950ba61734326864f0eee261c14f82530336385c13f47778c9a052c2b3865319aa0f62340c2a70bb20254329833f0e721a9c35982a5053e31ac7c6819b0d020c3a090c14b1c0a401c09084b68eeb0584994441982c2083403e841882432454302860b0ada048493b47438b4e2faa396c9170d2d1a1648786cc8cfb354c5304667960e3e84589466595522a7c4e88aa70c8f0854b1146078fba165e3b48da080c700a413f406180c2018c4dd457d948e0d1458c4559a88a25922abcb0916ae0e2c59e426d827228b41368a4e8a7b094c5c28e508a6b19f41864119823236b2298c4491f5d0ece02583b28a1300d4a56443d887a361a261cb1309862c442848531162e) (q (ReplayFast.packedGroup 6 0x2d8c0808b591f3e189c3ce890b0ce1090676b8aa7154213d455284bf0482025c516813915422a741e781d91e7109063488c8c83b355ec9488716830321a4393877482af0cfc0c0411991f61a5a065c52f16760c3c182868d059d0276247916b122e2fda02bc11900ae0a9c0a581cb037e0714067804d09e202740ec92db29ca130204ec05704fa071402586b102ae1b441bb86cf0ca9015e02b810b00ae052c065810f0396013436886cf02320714025845b03b2152c40940578d9e072c0e2854b037e0714364827d019e18e402590e10232052c0e5854103b2015c9e686b10482515c23383b3013a242c44d91e4848303ec1204541823213040df81c509e21b44284c04d0845090621c88210985046608c814b019e12f436480d5009a072c0df81c500961b4435281d900ae0a3458682411611046606a84bd0232013402593cd097612b419f9525097a1b4466c8e3c86171c145e888a285b30b6418542298c1e2e8a072c22901c9048e0918698815f005405740398ce600e226ec5d90c8910160218508858700941614377854e0dda1e3c5d70c690d9e27e872886130cfc88f42dd955e41fa150c14b1ae1044e1688da4821b137416e4049a9ee1504765815b0092339c04a82a3054e09e48ea80750a8e585c086830f026e011c6888c950732044c65393bf1a7a2b4437e8fe521e2169c202411394962d5459e922b078d04360ad8095021a044c70a836723aa199c02391f5115e32541cc867d1de20a84184466786ce32440d8c1d503622a522a3c5411d96056c0248ce71266025414e82a3054e47542fd84eb00c232441878b0915d62c5430e867d0cce31ac4d185471185199e5848ce70cce4efc25d8767122519f6009806700ca0e6463593be80c301848fa4049809200bc4f9445588aa3d6479f848d1ea91156a88849b1cf901260a5870902d21c3c38a859b29ee1a2436286b5009211542d185410cfa49ac04a467d9db210168568faf21e2432c021840525e919c69ff8cc7033518fe5dc8a091aee2f3a314ca5913f62d8420c8b728c0f25b445c8883017e46d496e827e8bef18042ba45e98c0214342bad28321cd13de90094f10d5e1aac27b43a58eb6486c432880f0a7615d20f1c07d2cb2078c1d245bb833e037c14d8afe8afb295c4fc807d16a915a67198b08829b2bdc06f814d275515865738add15c50a166a2838d264e0a1228ec1950572226a274c05b2731139e0278af887ff0ffc7a140af804a02bc62944e58b22163487d44e1821e1ffa26bc2ed05ce3cba268cfd500be4272084cae5021112e644e93ed088912c63b38d0a894b519c4934489a70a3d7223ec57d16551196232804300763b22232ce5b1f1d11862ef942688b7025c10c86b080733a2474c80391df510de00a801d12d6248a1ddca8d12f646b46ac820087670ff425e840087331a9c48441c7838e12221bbc6290c4e4ec20c0c18127150dbe3aa95832c950d9e0878094867306c454e43339962553a198c5a525e90c4e6ad814686171f9c89683130722002c640430996122cf458e839916590b1e9e8856d058e4f3c03589ba85d716c42568415279e0fe400f91fd0aca19c4abb8696811b023404942af80520eec0f582af0c92098423542af8fba16544ca83bb03d222ccb1587630bf6531c2d786c50dca0a6c66a82ae84a70eec0f481e72c560a8c0a582530ec617ec014861104f2182414d91f119fa0abc3488606855f25d450c910e84a70a8c14d822f0ec6184430482af04a617a44658de0855f00a430889950b6e16ec1398ba3200d09ce38482728527010c4814275853609d4031428f8e1a1c4c0ae828f054e2eaa0aec14b117609e438684bf08fa184430482a702ba0fb4a748a3502961c5427585c10d2e18d430a9171012e4b8c6488abb15bd095e4598c6a839f025c7d48f2282bb0a3c327815c82cb025c53f8f2282bb073c2e0870d0d2e12fc02880290c2a17eca748165146a025c0ae8f22839f1c4c38685af0c9e531a0b3cceb051636520aeca7f0c7e56620a8c1630901048e17582e91ea103ae598869f06cd02860368e11055e01b40ae80eb02a202845338be117924a4c140829b14e62ef41d28a0c814301b4a9781cf097603ac0b38123014245140738d3f1a71073e07581cf02de13020e7c06d2a5d054609180a100da451418583312a5d03ae09180a100da45142d9929304ae0cc425f829b061216cc036825702ce048c8a280a11e460abc1178151161a04ec98880eb15610546533867d09d6106c6be4123814201b48a285b30752095c0e78331060903ae4b39342814316cc036825725260a4c0508123228a07e40f4822f053a0a7c53781510d7e03ac1998f53009e3ad2199c9671489054603685b325260a7414f8a6f045e07a40fc91450246095c198815122820ccc75a41518096259c18381508667048c036822f076645048a2806d0b664a4c14e829f14de53ea194d27118cd0b1e20a91e6855f0b4403692930526073c2d98257066245147b341cf8b6608bc4a641a1808629d2020c041007e45520a9d34b012e3cba0a6d19f033d02b60878862815740140e74073979a2f1c559842709fa436a034ce7508ca43c2026c04d107a4fac0ce81a1058a553c964812900d258747048639097e0b1a034c069025202ac02682c504ee052c0a681a1107a4fac0ce934702a6) (ReplayFast.packedGroup 6 0x2dfc0be8aa916d203c45bd85050ec6295c09d9199067e0d545c98b2682fb03bc4fc8a57041a2da49338b7b02fa086c3b195c916ee13b429f885d0f46060458a874b2b162c9a0c0d52502fb499c5bd83ed16d225a45a4411581de27e414d963715fd03c60d29625162a295c0788b7f071e054a078d625034a566452b8b150fba03bc4fc814b0452054c383838316ee2ce41b386e5184e0b545af40ef81de0a8c5a440ef96d203c40778b7a81e30eac645875b02fa0cfc1a39215162a0454554922f24362ce442e8859270a213442880f116e10456645817d068e2c541d59215067e14ec107814b04320fb45bf932b10ca203c06a891f022a49e4044838109824e1459c417d9f42140c28284ed055903c664581610eb60eac418922f0302494458a8b3916ee1b7490a40ef897e04341d584bf0ece0b0425d817d242a08845aa82d703e607e407780f1140e22cc66d805e85af12fc3b384bb19160b040be8347162a0eac90a86a705ae2aa45aa8b69079e08842a58b71135e0a7415e91fd05f61b7428a8b3916fe0c160c3828485f72da45bb852508e24804a62906a85af2d545b483cf04422dc40a58d5d123e2ddc33b8471215505f6110854b19162dc40b08b6916aa083c0a5817d1552499c6ae8b7f16ee0f3c3d08471162a247c0868677207d05f60b0820f027650bc0be8b7f0f3e1454424885103022dda156cb7f15520ab45bb42c185822dc425d833f06090b0619f8c8b02c20b5c1608809109e1e8c17d8c6d255a2c9c1a98b15027a2da217dc3df067e0bec5aa84bf060b25bc5bd42fb867e0eac00383e116be25bc5bd94cb19ba1b4402f42d7991605841608847109e083c1db917f0e461d545bd8b7f097e499c5aa8b69155200b41e7813b0eea128c5bb867919190b06645820f101e1ea41db917f0eaa2dec5bf926716d24c04554425f841213cc918424ba76e0c5487b42418d4215ec2b2856d200e13644a38d4717121922050c0a10e7d0766009801d049624220b9c61b0eae4d5a0aecbf919b1017e2018cd9012a00e60ae805f19b232c401c8e8d021e4efc65a8f9708ca227478691a31a3a57bc21a94491a761e2c2668239194e1ef4177839f052626342d2909c82bb336420191d480bf012466c403999b2012466c840315463854ab5862b0c5e0f2c3a0810f277e0a8c4998977269231ac1888337007215fc65a82390f7a44b4609805f1d1a13442268ed4825b47042ed4113803600a2086c3d7002e0f542b295c101364fdc0ce84bb021347f45e240cb84be0b2200dc0cb0212044c04482a70846052c4f9870f0e1218243ce801a819704b404482a302960424929859b04f209f414e8ca129160f1441e8013002e04340ae870f0e1218248f8852d19fa00b40659084821b042415389f2821304b404482a702120a8c120859d18b209e47049347078a32441878ca1175a41e43374109897a04b460f810d054e044c044812d0846090462c84bf23b2100400e801f19ce05cc27191fd08720422086c2a704824764ad7812d0226022413c81d901e20b0474882d705f64fb4086830504fa3d7a182c2a719ce130c1bc825e85f704b41d1831e85af04b41208089058209f47fd42c18226022415380f92b3a403a120c6090c2204b4089814b24ed04b615385fd025a184ca3e85eb121505aea408560825b0e9c2078089074e1b2414e8609054605a40a585fd067e044c704881d00261d7425f890f025a14b438686e31d9e302a096c14b128622f2089c16b02261b1c08982a71366044c2ca81690ba21aec25f89310c2a04b415380971e5e56642e085fb054628d416b412d82261aec2ca85d11262185425f8b0f09d60a9c306814b127e05a42e082790bf60a8c1608c9282270bec09687390e6205ac12082a304f21acc35086a718d6044c5c18de320650bee1208595054e51f216bd48f14fd04b6120814b02d604b4ae7894c825b0a9c1208595025a4fb418f829d02d6022415182790bf6184c62c91d90bd612fc16b80d5078a0a84a458e09170a095c85242d78b820a9c28f90a719a61bac17d412d85ae17b418f812d06ee05ac12085c1054e17ec25f830486ef035447e4305983e0bee7ba92c085af0904153802a848318240ae82a7053a09040a582fb120a1d1a120c609029616542e888c682d705ac304814b078d05ae153814d8d721b2c4d5412387f20fec2b69540821b15940894101824e4dc207dcfb31d3a113c7d740ab82460b5a016c101005a499c27580fb16ce13bc0558b6481f70404016926709d6140427a8b7501571b8c0b488d3231a52ac35b402d820213ac1208439060a00b42868a5913f6065c10e84bf1e3a2d5c04a83cf00fa3982016c377060a040421c824109d62dac10e84bf169e12ec5b1876716821d544f88a4f032e052c20c8df716b22c8496d8b690c02078c0a6833f068e18cc07d8b0d021a08044d78ae902d610c401680d701550ddeaea843884bb09743ee4305860a2dac27a8b78860b143427d8b6484bb086c0cb88ad00ae0742120c4390202086427588ea8203040412e8aa10a262daa080ced70482143c0808b6683b3022413e8ca0820313ac3b0926b048213f42878b652a7213ac120850f09fa12fc5b286e3020227c40638b4116d22d3c527807d11ca0d1c7508b0d1b9a18b46e7410196ca27c406381d9149e2d3c37187610976))) (q (ReplayFast.packedGroup 6 0x2bdc527820d01be041c57b80d70f2a22244b640238446293c06b92670aee025c3ee80c506aa4604383829b15ee04e401189f1018e2a82011cf2f13e2083406f81050f1a46d48ef825b193e487c114815f166a008a114cabf17e20e0c5d04225842a15143fb8d6083f325c46f741f391ea34620f3c21125c5073655c8ab509da2ada0bdcf831caa3f44843803500b21d22091c4ad024505ae7768d551d3905868578fd519e63982062c161054a193c00c8049022605ec062833f0c1e09f413c81cd05a224bc0b594b913da2cf45258a9d16ae031ca17863082fb044c948416b82fa334c36482830a4a306c17e8bb7022a05ac73a41cd8226012413c860f0d924a4404b81cd02fa3b4c35641cda97206ee7d48f2e834f384c0d98e7482f705ec0b04069a1e201a467890ca82ff0ee4112417b8c1e17f4062817b067e00642938029012a006413e82790c1e0f54152960502fa334c0e6906506bd05f61528b3a82f7193c0b0c0c51745047e02b809681cf0e345be40c580360a9c57040af8d8631a2050c09d00f61d74a398d010e3e24dc372816127ee056c073829b023e4ddcaf780af051609fca028da90dd6551c187866d0142265c719919c815f4ddc0ad80c5015d047e08f959082c312ec71b40afa346039c2e08da90be602bc37581f9254a22cc187922b173d031666191a3015e4a94187852e813b0274a638649243a1a8c2d986cd055e0aa413c827d2522229c222409d82960cf460e86090c22088c93b8a2904a501ee0b48051091e01ec25b8639013a499c0a590070e3e130406287c9121a2754135827e818b123c38f848f0c72542c4b5939f1a0101ee04e9267091e01eca9282f70536130a03dc07b067e123c3b5407b818a13ac933848f00f60c3c64892f7010e45f203dc48f05ee1b4404a80c50a3213ac247875d00f605ec0199267034a1bcca398087238e05820bdc6d1018a146404e8dcf0f92059c043827f1c02468a03dc09d018a025401986d10a3213ac247875d1a52499c0d286f3259207248e38c1928e615b42d181611b9e1f2461e830d05020a449f7813522f650343298f071c5201ec62a4161a5ee4c3c56c805f06ea0f3c72e89b721550316247871e813b052c028809d091e03143258c84818b0314aa9409d8296006404e411f998e33aa062c60b0c0a1a1203bc2691d2100463ac817d068a01dc405951502c2084c1cd80df07ca0d84008407781be1d640b687e110de067c42a8991275622d42ff82f0802305f41a3817f00ee21243c8801080ef05f43ac87a3109a00440b68795101622240bd951480230e6c10980df02c20d1c0bf83e3014a46d44c8882d04560d140cf8d7f10aa031403b81a726c21f443e6912b04ce47ac2ae927500221eb408f84a6834f1a742d584aa8303180449c8d6c82f70e6c10980df02c205f41a3817f07c602948da8991068a1d649d5896d116a35b43ed87d710021f2c1ca8d23034e05ea0bfc7590f1a20144418d7f2a2a4eac4b680c712724f720bec0df0eb2187410988c129824dac5f3935f011e202440285ff00fa1fc48da89910b4e0bc42e3935110e20c844ce4153a382017a08acb4f13e201f452740efa26e1d9415e84af1345035e0be8a5716d20454593815f01ae2c541a1882516f603bc4fc820d0f4212fc5aa40f182fa295c5b48115164e057c06b8b15068620945bd80f12b9a2aa208ac0ef16d2295c0be80d7162a054c5a4937d10121e8c1a38115027a12fc2be817e82a704541aa87dc822b05f45b480d7162a295c5bd84a910ca203c9be8b49022a0e3cac58aa8822b295c0be80d7162a2da42548865101e4df45a4958b02a5035e52b80d7164e057c0c08115155254945a4921502fa295c5b480ef13f20834443880d10c212a45bd875523ee12fc2be40d796d205f40dd8b7b03020454554952524962d22067c0d7019e23c20ddc18102fa03bc4fc958916921d540dd8b390db200b40f3833f0d4e07cc33c830a83e71d9c07786d3097e056c2be8e5483cf05f436c958916921d5407789f914ae0834443880710da1c1433c83530d4e1d9c36984bf02b615f472141bbab12045455480ef03cd060608a8aa902fa03bc0c08b4907022ce40dd81e78a3a0aa20ddc17d03022d245b49215037642345bd41bb897e295c593818102fa2d243aa80ef13f237dc5aa4181822a5494554411582fa03bc4fc8a57041a2da40c0838d070e2d2459c80f105360d445bd8aff164e12a406f885f10ca10bc0b681a9022906060be8b690a22295c07789f9030203c45bd84a910b61ebc06381ba8303295c5b4817d01de2d240c08b39050a06245bb8d0d055106060be8a5716d20c145a4417d83022d245bf817d1552295c0f38b150712054a0f3c18116922dfc0be8aa914ae2da407781e716f648bc1d28b39067e13dc90a41e796fe1a445b480ef191a2ddc0f384bb16e211c45c482410afa02542418e7283cf2dfc0be8aa916d21a446468b7709f20cfc0c08b4914ae2da45bf817d155204ec07789f9041a093c6138b39283254a4913418196fe06040be8aa916d203c45bd850501de27e452b820d06ae079c5a28b550a7e448c2dd41e786ae1a4415780290b2d06065bf818103d2079c0be8aa916d203c45bd850514ae04ec58a815307062ce437291f1268a07cc5938343172507ce1aa8dcd04f222cc2db84b28303) (q (ReplayFast.packedGroup 6 0x3b24006800f018a40f417386c5215e56f43de87d51da21774ac6400f9f1e031481e82e70d8a42bcade87c310021bcc38a8395036642b2006c00508ca3e3c00190b10d8a166c0a5835b06ba4054335800d001e111425c955b0e1e1c243ce82f0801f000c05490b0801b0a9400c860f16750016001827d2161000e7c785e1000a01fc0068e6120d2003c08780a3207a0b9c00190b30d8a42bcade854f0f7a1f5413391eb0132428c37690ad0dfe0e540d29482800717842c686fb014a1f5413380030132457c3e18801072a069495240a58df61ff41ca81a509c1028e0068e61001e01fc02b80f0801f00147c7858d1d9211949ee87d51c0d00368348f8f000a00d42c6812f207a08e43de87d523d602942f082630c3a099c0518099001e00243e188010fce44b43b8807f01c63b240258d8f05ce0cbc0069015024e0504099855504923f541d88289177646d42af909c826740f47c782e7006a163411c87c310021ef4896804b044e1edc0c590af0d8a42cc0998142831732042d28fd5177642720a1c6fb072a06948844141824e40f47c782e7006a0c4488b90b302661bec1658657085900361738267014600340048263031e0ac40c583170cc214f41444133a07a3e3c17380350b1a08e43e1880110d642cc37d8395034a050a097cf8f006a01fc2f0858d20d204bc16882fd0606457c80a90b317661ef2097c07f01c63b24834805700963e3c01a80050bc2163409790b30d8a42bc18a87bd0faa44b41318281061a3f546918311222e405437a9127215504be03f80e31d9241a402b804b1f1e00d42f0887b05ea1ef45d9912f2029038e7c78035000a4f743ea87bd062a42bc36290b310f641a2052cf8f006a01fc00285e10b1a08e46e587bd0faa4f741338ec90132029415380d6814b3c8483486ff215901fe00285e11f1e163479c803f025e3984099903d05da08a48af87bd0f8a1f0c3e087d50f361e0c3fc887d27ba099c13191eb0012003407180a500fe1e640a0820708f604143c6878f236a20a40d586030a1a114a0d5c99106320d32099cf39035642bc0978e611f1e0c5400287bd0faa47ac85187c310d61f9c83481330d9242ca099c2e50d064054855802d0cea04ccaf490ac83570cfc00285e11f1e16342e086c521660be40a387bd0f861f043ea880110fa098c83486fb2a761cdc1c9861d0356023a097cf3902b600147c7803f0b1a41a4179915f0f7a1f549ee8ec9008a04bc033808c825f3e3c01f82f082570c4418781d6800b3e3c2c6835b06420014095812f039642ac187916483973e3c8598f39028e1f0c435903d05de2f020a1d069009642cc7c7814328b642b4ab790aa825f0014095830b1d9204bc01690ad0287072c02594e2825f3e3c00290b3025640f4177832106b636d432b90690df62d6a095c32106163b2484d8f39000a42cc190835b025642ac8b2835327dd04ae7c781470f8621ac3419068800b0c841ad8f8f0b1a1b1477a866b215e3ce401f8005207a0bfc6dc82cd05923f5400b801f062208e43de912d1a46023473040059f1e0c841ad8ef51e721b14857866b06163b2417686210f861fe48348005034a0dfc0a1834906220b3c095812f07a5050e79c8f8f0c421efc3b98229066e043c1988dac800b0c841ad8ef51e721b148578f8f0c421f143cd82ed067e0c2c764858d066a00140a183371aa242aa19ac32106b63bd479c86c5215e0c2c7648f8f0b1a0cf4248833521590cf636290af1f1e0c841ad8ef51e720bb41858ec90c421f0c3fc833f21564fbc6a88311069a0cde06e8228866b3ce47c786210f7e1dcc176847f0452043c06e871906633f542018578864340541ae9068861b42cc36290af1f1e4704acd909c8617096c3f54181813e0602182c05f084627b217dc9eb21262cf2178d09d215e017c19842d794b20e2c52142d5881e2d3a10fc18527aa0daa078c0471c1e0232031c29b054a1b44362821f0fba0b5436282f106ae5494183812727921b14178835705360c1ca92962505ae018c13c80f11a0e4e52078c36d28824baa031c35705360a943b4919903d607a4101821f2a4a589436285c104fe018c2fd859514de192413089950b5e11ac4598cd50dde03c433285430c8229444458b2513ee2dd45cc8189085d0bc636895cd012d0b561878c910b820b5216bc6d122820a8c2e087dd054a1b1414d82d719220b5216bc6c522820c3a16ac0f115d627946c28b1285670acc2da42c19daa433c22390c683cb07943f18990857b18042839246855f09ac629401d803a005404641a3834602b2156c14b23c1094e30080d681d703ac791404180823bea127c1f52261090619a91ba845f446473c42299cc205dc79c4051880608a402882412381014620182290eba48742d9822f0da21ae402882530026007ca3984b3049e2e6c372895319a1094e949824f880608a4120c6d1014101463688051061e383c94980a1853a0282115c403128908a610d84030ba631fa10dc14b0e5905fe0a589170969055e2a4817e8273127c54141159ff2463c7ec4107868a4d7a014c02316ce00a455089f101ae0a6c4ac8af6805327c452780d7020e0454106821b0ed20a6c0148af712e62dac24795c91a022d9436a84c6822b008c5b3410780462d9c06b802300f64e0c5278b4f02ae5732011c02316d612fc08a89f10536) (ReplayFast.packedGroup 6 0x2c24f945b1c41002e17a804307ea459a003c0b9000e035406980890806042c0888e3101e21424005800300362a140c88e7315f2125471040f1800e1b149f5801b811202e472a8e311cf60bd400d807f0806000c599823b1c4203c473940b9800e0334069801b0016000c08581110296046429b88e9024e3ecc05c8c0d0482133429840b9829612b42fc83f101723032093c0070232002c0858111029614dc00d80030356100c5614119800e052c00d800b000606ac088810b01aa034c20180ff0232557c20a80591c062a145618fe3092a0fdc784405981fe3eb47b18fb100b2574424a8af91df90466003800b0232001c04485090d8a006c0058003035603fc093841f0101049e2018a848233022428486c50036000c0d5840301fe33147ce805b0f0103c600380d501a6516a06dc0ff1f5e107c8654081a192124c868400b809a001a004d0cf23823fa2003c0890036100c07f829d01b6001c0048f4f1c42163470188a51e12016c8e08f42801303c4207800701e2022406d8033053a006c20180091cf2384c735858d276e1efc3b98447089e39bc73a83eb1ce6002c73d86c51cee16942e3400b8112006c73c93b70f8621ac2c682a701ae0be424b8601299d002600d840301fe00242728239114a34c43de800b00a6016c7ed81770fce411c8688251064e0be418883912031002600d840301fe1b1408c87c50f060204004805b219a3b54867858103de41d208cc239049632e2003c0f10112036c019829d00363ecc74e8e311dfa04643bf8447089e3e8c7d783eb1f5a0f0c08d819d1f3a016caa58f650462481c8a180070cd6167c97c4119811238c420180ff0102016c2078f9c81e3036c14e80030112006c201930501e2159c8e08b33084603b636295b881b7022414e948b0036036c44e80f1107e03b44dd40f1803602240998003080603fc982918b1c062e7206dc089003609fc078825b24a60f340a580cb009e0a8c08c80db162e23dc71c8219024e319206dc3cd0232032c02782a32916328416e8b3b2932522c65082dd15560a9c06b829d160218741518b4b0eb2296410783072b0a0cfc5bc83b7101a201443091b504be0a1c5be80db1ebd06ae1e691c70b16161436290f6831f297c380418b8da22fd20b0cad1070211f20a1cafd168e530c64b4141829607ca099d1c70d8a3e5a098c651140e04c424540f381e62484100412f80fa089208cc0030186044c25f808715ad041e2c0913f1b9503c68a095c1081e13fa071d0870df643e2065c00324a6000c06180cb01c61bec20d90f9081e434420e8e0900fe3ed430089a081c7038c207841d0836100c72a908720ea3f4c7c140e38196103c20d8403009e0b442e4810101c6421c83a9083201a16041df85a50cc608b4078859f07ba118483e40f1809e0a32071c04f0de61bdc1c58385051a013c1688101081e04dc2cf86c90ad6025c4b581b7097e57348ab81dd17de14845ff8c01068614e2065ce092112032c168810120460b4c16f90590d9243ea065c40f1c12433c20e841b21ee100c0268fb3250e4b12061d50b000502ee17a94f4814716047d9407f9cf240c472a40079f6a001c7c1405d8d8a0bda015d257047a43da003cefd0b1200cc7d68c070a521de420481291d39000e03f800d2162003c3c290af00063fd47c7827720d23b249db87bd0f8644b440080a305020a2c015829b01ae3f5403a80070c76169c12382450012002c029805d01763ce460881ef1bce180408383968177011c04640a3a0d23e3c06182e7207a000c7fa8277001a468c90380a3024e0bf419580bb113a57cc68e845721623e3c76493b70f7a1dc403f800f215e4d247308891213a0acc36783d88187028c0018ff504ee00348d1889d018642aca14835b240e42c47c78ec9276e1f0c400886b20d2032c1ca81a501c60c0404b40e3801e1e14a5890b28197003403f82532161028e0018ff504ee00348d1942906b642c47c7906900fe003c3c28f391822094c39b402b801e000c0158ff480ff000c7fa80a3128209dc03f40079f1e0b9c003903c814b366c2e240a380063fd413b800f00fe09bc00680998eca225a03fc00d234500ae140828b02c1003e36290b31f1e1b4481e82ef00063fd413c827720d242c423286fb085a196c85591a301862272006c00304f23fd2002c9331fe626f2001d069000642c4062903d04b63e3c173814b000a42cc2c8800d0de6003c85795bd16b629e43df85550cb640543b985c72156017c61d8fef18b616f4252400f801a001400190b10296003c01690ac801f1bcc85980c5207a3e3c38680491cc200d41a786570231003600190b1001a09f4764400d9f1e00148598591000642c4062903d05ce17943de87c30f7e1f544358773001e3b448f585530ab6178c00690af0cfe170c3a886fd0c8622244158450801b3e3c00290b30bca1ef43ea800f1da217740068003005642c2007c00d01ae0d7480a836306b600347c78005216617943e187f910d61ef43ea809f0b22000c85880c5207a0b9c6c791d901960c441a5800f0c3a185c132400f875a0e0423986590cfd00367c78005216617943df87730076164400190b10c6e193c85782f10b86169c8a58fd4800b000c85880c5207a3e3c17386c5215e1e14ade87bd0f7e1f543b980051d92003476885532aae000c8588f8f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x51c3e1886b05f2164424393c31d5d039e2e080e71d91036e2e0840301863a2c0a387bd1d920be42c887c310d62f047728227093a3b9c1f592911dba3bac1e085df01b6039eae086a881b7315c2568eab090e169c9788eae81ab3bb406d849701aa3b9206dcc0f01b64b1476a40db85aa3b2206acec9181e4b1476a8c5713123aaa069c0d31d92167c2c38ac11751034e3648eb6819b103c76a40c98cd23b9205cc0c72649027e1049676811f01949ac408b81be0d9423a87e50632223a044ceb11d7a3b0476196411d2d02162018059a522017a017c403190e030c1ff8e2080330164153860f022600bc042892f0c9e006413e82a51b8a2a7498e8304810b00bc02c864f02fa336203cc0030de23ae202cc04922960314497819a804b2444a0e4015804a00541574055893e124c7a44021803601e478c8f8a803731c4797400b827251da003c375093e2b62000c0070016006c03a82a3053a0004010805500b2022400182a701ae13ac2e0948b010a47249698203011655ac18f86972abe109436a84d31166023c5788a9b2cce2d1a047c759011e18745498afd09962bea047c5591dbe023a045c2a701ae001c00086c50b820a7415186150c924b8c57e8b4702862a9c64b837101cd0216042855916a62bf45ae8b47080e14cc45a408980060a9c03a86c52916328411094cb0976336c5658b510d2e1e5c459832924563a84203808080b30084003800b00ea006c1538001053a522c20885ad2ad604342d684110d961a5ca918479002e133c0e340558da20002010c00700024fd4005801b00021b1400382a70006227401682612386036a000c00b00360a741518007054e03fc000800300420154774844b21e101563c280030816035c59e8af30eb20da4001840b2812380c02a889d0bf61f7a010c0010f0a000c005801b053a001c07f802100b2102c5799305255250247018053173a00248c8811d07622d3202cc0210002006c786402189d60004001800b00ea006c14e82a32916328400382a70bf6031413c828f00b2102c62c802080b30a9c06b8a4b167a2bcc10788e709be0b742ab4021801601d400d82a701ae00043c280030546001c07f8ee91f62190482b8fff210e107c44482e7013e1e24866886125960694aaf9447127a2cec47b95d91ebe3b7a000c01b000e008400092911dd243dc22390dd07d6026c87540018016001c000805901fe4aa4948819d219d01669488fb280030084003801b00023a742238fa307d6026c7d640018b020164005801b054e035c2fd8021053a0a8c00380ff2552022459e8af30a3600044528e03010e01545df8a9c811301d40ce82c100ff0fac5f64059800e0f34061800b01fe3bf4954819d1e85008600580ff004200b47d792a9033a432a010c02d21e1006e00d80d501a6002c03a8007053a0a8c085811104ee3e0c01091c100fe0f5c00192c700b20a0ca68407f853a00848e0801b0546035406980070d8a16c48f386d11eee538c12b4021803609f47d98f8304ee0a8c06680d5001601d400382a70042343c362921d00063a0c606853104f657cc68085a88043006c7c1827705460354069800b00ea001c4dc80211b8a534404591f103e25152010c00701aa0a8c13e801b1f06002c03a89b91f66052c14e80cd01a601fc0108003273a37141b894d080ff044445b88c5120100861e68531181a221426a401b819a002c03a8007054e03fc00d8021210e4aa42c390752abe3f44701804d2971008601690851a1e48742b88003022a3f642c9841f09a641d415986968037052c06a80d30016001c151810b022209dc00d8587004253446e28ac30dca0dea010c40b07ae000a00dc2a701ae044408582a3053a033406a80d3001601d4003801b153a2a4c54d8a2d0c3a083c0f3808f154e0cfc0bb8345152e33741cc8a450006557c541401b854e035c13e827705460a740058035000e006c30a861d0c2e0214578831f06fe0e24577823504f61ef490e87d504c63ffa00dc27d05460a7400d8af1071a0dfc1c48b0115de344c575401b854e035c6e4811102160a8c06a800700362cf45248b4719ba2914a0d8b4080370a9c06b802d04fa09dc151800b006a033406a80d3000e03fc1c6837f071222d410482351112023c3e287b30f06052c00d88f716762b4446287f28037006c045921f23e2014c10f817715e9006e19f847d0a5e53441cc8dcf0d220142005c00b000e000c99d801b0016000c0038e13005a39d4010809b1ce5008694883eb1cf2111c737401b80160b14001400b8016043c1e6801b0092468a00dc00723aa3b2c14e801b00920f3423280210f0a4c14a7d8b9d157a1f0c43583cd113a008478680610ace0bb4a6b8039879a2274030856723aa57cc01082a701ae0f3c01c904918f61e2cadc855106261804876401b80ca469c08e941e8017006c03f919b019a08bcaf98e79001638c41e682a7053a042c08882770d8a39545388e3b1ce603d471f82951c420bcc24a932100be16d43c5407f84fa006e0058e31079a0a9c07f8e132312031413c8e491c763954173809f01921a2c1ed81a680170f34005918b0016384c73d8e310b260f3415380ff018a09e460f8e3b1caa027c0f787891c42069c147868b23b20a4c5c08e72801709f406980d51c6239e473d85930086395403f82f522ce1f0c4358c731ce6) (ReplayFast.packedGroup 6 0x1ae035804d809a000a035c5c100320f3460680678162026201ac0191f660064037803500de0064035806700060a9c20e93cb0122030c64888b11fd101be00c806b20b2019c0018587054e18dc20180c31e9e00fc0378e792796024487d87431fd101be00c80670006170403a806e80d7019c00185c100320ccc035806f833a4a12035c01900ce000c19980359cf200d42c380190c6e3fb43df87732b4601bc7f440678126020c19f8009079a01ac0cd8067082e34ca049c0090b0e006431b9059014602ec04990cf01ba268473c406b8012037400c863700d639e205dc01920b23ecc03280a32296024a051c40308163b2c73c409380323fa431b905d2b45020e00c90cf079a3ecc2e0805f00ca18dc82e8cf080df00647d9863700d7452c4d090ce80b70cfc00c85c11102494c62440538c6e014c0bb8f77033a26848234053804a00c400c8065053e18dc3a6805b10ee21e43c187c71a0a020c0298fed1ec649347ce405d804a4edc3df877300b718dc2a6402b8c6e011c004800300d60094065805d005639dc3b793b70f8a1e0c2c6803b077e016c62e88a50076029c22780c121e2046c1f590ea80d700949db87bf0ee61f0443e87bd0ee2163401d81070c0639dc3b780a70aa6178402d83e719ae3ffa02ec025276e1efc3b9858d008e0a7c31b8e211e9a2684ad18f4323823c22015c2f300ba00949db87bf0ee6163414f86370056470484395a31fa100ae0238637003f41d484389a11ca90026012844d003e0024023801921ee3d3c73c840b00d600ac179908880570f3401293211316468463d889c80130f3400c802b01da0f34023829f0012066c0a9914b00d701ac012400980560f34023829f004a002436483748013006431b800900d7164c00c86371b7a11343df90f7133e433a004c59307be36f422687bf21ee57f4004402b8032007caa986250c4e00ac1d9806f00d626ecad0402b8cf200644408c492aa6188c31283cd0b42011c31b815d01264f1c01582e3132640844d0901880570f3400c8637004a00ac3df95b50ee61532049c3cd0cf200644408c4902ba011c5e284931509007e1e6801e808f056c023408d8b464a5c48840658b0e028a023c22b053e006431b802500ca0f34a4995b3089a56d455e87bf0ee6011a032d5c10005011e67895a3001100e64f5922313ed007e14f80192346137400f91370336052c795942900c9007e36886a709ba1b140cd80392526007c3d384dd0336174c09685cd0032011a032c01904fd011e07788d7234500e60cd91370eca584a012c039008e034c01c80471c26033474e8593079a3adc0328eed05de2a1c01287c3266221ac17580e480cb3adc0238e131d3a03341e686c5266200941738ebe804b3a740668593079a1194012865f22be3aac3e18bc30ef9011e74e8025019a105c0338d1101263a2c76580171d6e0bb40238cb7028a3b92023ce9d05da03342c983cd08ca009477680c9235e3ba40fb8ee480733b5474e8025019a00e436286d11dda3adc023815b1c25011e20384e880733b5406683cd1dd2017c2d280cd1d3a0f3423292f4806f100c976805e804b02ec3648eb7019a02ec3628ee90b0a00dc74e806500723a2c0238025011900e602483cd102a0bb43e19321234621ac2018039012901963628ee91d3a0334012808d002e011c74582ed092a350c7728cb71da9009606683cd08ca3a74774801f00ca019c02f802505a20bb49a48e8a817700dc0ad80cd1dda163c01b80d5018a3bac74e80db1d7e1bec05d40db819a0f34776849f2cd23a2c0238ebb2799035677480371d6e3a74064c0cd1dda163c02182ef106e350c3de87c31daa21ac20b80e5117e12b475582d9090e3aba01bce1301a63adc0bb8e8b01aa3ba47098e9d1d6e033475f82e7187e350c76a80371dce126424680c91dd900de77480cd079a4cc47098e9d1d6e3afc1738a030f7e1dcc2a68637006e535c7558d431daa01c4a0e85a3187e052c06d96690152468c35a86c1076617c422f845d12ee1e2c4b587d281b7052c9e88c7b0ae6159421591a081ab3a7475b80cd0b261b1477682ef150e1f0c43586cb0d72035475780e510223b542038e650932036c77340e59dda03341e68ee52cd2353a06dc2330d9603341e686750ff6090c47d91a281ab1b147768a870f8621ac0668593006e0f3464c865d19360d3c24c96690de63b9c16382431daa05e475580d503ea26ac75f86fb1dd5035670783a881a71b440668e13006e0f349988ee901a61b2477640d3818a3bac74e8ebf05ea1bec97a85550859033606680d324a63b22069cec91d16033436293cb1dd2384c74e80d51daa016c06940d5833a3b22066ce9d1dda3b242c880e51dca03348a08e8b0c7a0c4a066cec91dd203c406682d1020218f2066cee91dda036c76480d501ce3a2c2d280cd018503c677680db01ca3b9432d816b01aa3a2c0658b5a81cb3bb42c88ec901ca3ba406d80f101aa3a2c06181ff083a3b5411b8cc11c2503c616885c90c79039e7768ee901b6179a072cec922823bb474581470f7a18f43e1886b01ca4eec70987f90da23adc0bb812b0699039620d952300264f3c76a87e722823a2c2c88eaf02fa19746108eeb0df20c4477383eb1dba177c072952f1d55036e20180c31d16051c17c85910f8621ac5e08ee501b603c425680e681e3)) (q (ReplayFast.packedGroup 6 0x401e414180021f2209cc14b0add04de0008b88826b0004361413380021c6a097c00111c104b6000840c825700044f341278002360a092c0012411047600089a68237052c23441198002474a088c0011395043e0a5955a821b052c487410b80025012083c14b11fd04060008f0281ff00046d440fb80020aa207cc001139d03d60008a0c81e7000450240f180022852077c001141103b60008a1081cf00044e240e58002278a071c00113c9036e00089d081b300044f540d5800227a2069c00113a5032e00089fc819300044ff40c1800227ba05ec001139102ee0008a1c816b00044ed40a7800227c2052c001143d028e0008a2a8133000451340958002282a049c0011425024600089f6811f00044e0408d8002270a044c0011399020e00089fa80ff000450b407180022762037c00113c101ae00089be80d300044eb40678002277a032c0011401017600089c680b7000451040598002289202bc00113b901560008a0e80a700044fa404f8002288a026c01913e5012e0008094808f052c00c85ce808b011c3628044808f3814022c0190292321201fc21d032e145c01f935b03a100fe0e981d12c221c843af403b812e06ea017c001022600bc04a8019055247040be8cd9007d00be13c811300020a6c148802f012a00ea017c01901ae0a6c08980011c5e00bc2cd8049004a0f54001805f008900be08980c5061e023c062830f026e044c717801901ae382401280c3005e01161828b3d169a010e3ac928a80774ddc08980c5029601c42de877d198e12240b784a522c20aec01d859d0b360c3c45f8043008a52e44f683af01110116089814f200a0f2407980bd0862087405a90651c8d010e59d82e1079200b4832403b80324fb407c40398002031400c80d700720aa43ee804313c6187401d4043818a00fc3ee802500862bf452a80df0032035c06285fb033e1e540a0888916fa1d449d540438032031406b8757042a010c30e817b2b9a290454981ad025d010e00c80d70bf6525a01fc0c50fba044c00c80d70bf62bcc4f68f9b16a500ee00c80d70bf627dc3ab8643111221842a289c080730064000827901ae17ec140829b1d2205ec01c803f008627ac4f7803b13ed010e7488019018a035c0a08043008a2cfc44c8b5c808b010c59f8b61071a0e0454f8b2f0a3a2c7a021c01901ae17ec30d80432c5a2d1a021c01901ae044c2fd8759151e0f7c02c403f8226006406b85fb167a2d345a9803b805a232201cc28102f63a440898019018a035c2fd8039167a2d344f682130c3653040a0922b09be14741704039822605f402f84bb09b500de618830e806b057c34d82db0cc20c8a018c4b1245500ae9048038803f01548f74009803e4fdc004801f0d8a00ac01882a5053e0bdc05f80350da20c3a01ac2a715d62c1c58b89e501be1d549518be703ea23da018c01f0d8a3812015c02b003e4504004c01900060024982402b803e0a9c0158003006a00f40188d74806b0064153802d007a43ca018c0b10096006415380d900ae093a015d141003f007c00c90f7005609fc03380a68057006400f90f71f6209dc0188403005500c600c829f003e43dc7d8858d04ee0024012803b047200c486e942906b61f0c4008003210e030c7a682f3035a0e54abd80e28063006400f84251805007e14f801f004a00d422786370032019401880091b7a111c3df87730006011c01b8e6f1cea0fac739809b0806153201bc01f006200240018637134200dc0ce8403003e009401a844f0062002400c85c100ca36f43df87730006011c31b82c100fe01a201bc031003e017401a401f807e006400f8031006a019431b804d008a13840298f0f0bc23cbc0278f51006e20f400140378b82006401f804d006213840298035003e3c3c2f08065054e18dc1e68043157a00dc2318dcb0f7e14343b98f4b22a6568c0e181c90b46286c7844053838a06fc056404d807e014c2e08019006200d403282a70c6e016c0268abd0f7e10fc22487732b4617142d1806f1fbe1bb47f2405b8062006403286370066388411c89a10f7e3d0c3b9914b2b463c22029c0532aaa000a029c0350b82006415383cd087e3eac2058ad90dda08ba01fc5c1006a006402d806b000610fc01f80671f5500fe01a806b000618dc2e0803100b6112400c8065007e08e421f87bf0ee60a9c54285c5020e12542d1805300df47048d3869300d101ae00c8065006200fc11c87bf0ee618dcaaa854c80b700640328031007e08e43df8773054e18dc02d8413011a029202dc0190b820194018803f04721efc3b98035054e18dc001843f006e2a142e28107092a168c94b80538032019431b95a323063f7c63b8c7b1fc500de0228036809f54ec17a83e910fd007e13b801f006a0174018401f809e25041ad80310012100c0018035004a011c00c85c100ca18dc0ce957b005e007c60281ad0249013e01880090c6e00d401284470006011c73789a1033a431a018c06b004a0064ad985c100d6011c0018031033a26e2018c00300d6013c77e80471c62014c0018f8300d600940278efd035a00640238e310062019407d8c3907d61b2409a404f9f060064035829f004a00d431b95b3260a30e492980c3009e3ed402d84031eee01bc43a887d2a7617847b290e1240d01d6964800280df0064032863719e2568c7ce914b1ec5) (q (ReplayFast.packedGroup 6 0x4363ab80c7001d042e5c58367170d03be53e805d06ce2a0205ac6890d1e0294257810a814b1c2c3c5409f8d22123c04b4013814a1a4404f80130d1e1d7435b89a301de123c05a8341206502d60868168814b027c3ae80130d6e268c0d08691091e3d040b240138d221a3c3448107000e027c3ae801309d61c72009c1a10d121a3c01384af01ae2bdc0b180b500262d9c4ac8142802702d40b181a10d121a3c01384af01ae2bdc0838013014a305410380df025e0414374878d030e06244168bfd182e49d428a8724825f068400980a5018e02d2009c1630d22123c0978097002504be05a81630d121a3c25780d7250224ec40640b582c60684344868f095e035c083848f016a2b3c56d812f04261d641da932d101a20d4223927482c71a2434784af01ae041c07781a1091e058c05a8acf15b603f41a38a3882c70684344868f004e12bc06b8af70d22041c00380ef091e0e244c1884b130a029460a817d02c62d9a0bec0a50e0e05fc60b40ef813e0684344868f0d22123c3ae8ab501ea2ef4077837f175e043408384af000e2f5406b871d09d605f43838bdd02ff228405c410d93460f645c18271021905f65ef895f12ba03d401384af15ee035c0b1c163127903be0d08691177a123c55a80ef0f722f7a081c6890d1e12bc0bf81bc81df1a442478ab5034203bc5de80d7250220343ca8a6701ea3c9403e84bf179103be04f86890d1e12bc3c5409f83421a4424786e502fa2ad407a8baf177a0dfc0d38bdf01de025c53380d71e5e1d6404f880d0f661e540d581af097e2f2403e810283570dfc0c381b8834f0684348817d177a123c55a86e5175e0dfc3718bdd01ea13cc6bb417d82fa0686152802882fb123c372869102fa05a40c8c097016105f604b81a682d30df41c48ac481df3834077409f956a027c5d7415b94f6039205cc20701710556089846c82a7044c715414d818a076a098c00901f504b628b825c824705a431c4025804a1f6200cc01918b103be00c85d4819b1d740e040c385a21d12054c00d213102062e8815480eb01d4066406187420c6c18e81e4805f09f4017405f8226010e021800c80b7006402d80fa8087010c003805b035604b202dc2791d21010e25d8cc70356001c00c937701f500960d5800c80270444797400b88e2016a003c27d00920094009811300be006400380d700160bdc0778bc7032206ac5dc875925224a2c001400b82263f740ea8338800f004c0628007183e1b140be852a800f004c0d8801300be3f7417b81132522000c01280130086007c00580068087006406b8bd50c3603d427585fb1ec22f7c0d580431779004e089805f018a02a47f08061018644d460f801304f23fbc0918b0901022c32091c5b907fa15b488240a9801a017c04b801924ce08740ef405f834205340898019018a1d9c02f87930a9607a4ad480a902a62f22054c14d0ece017c2a5821d012e05f406281e90f2602a40d6917c8017048c0054039803200e202fc113252205342a480a9018a12ec3b381a1026250d404b8e7f0fba499c6ae8d7302b612c402f8a6318cd056e00c86b9135504c694881b30262299c07a8bd508322f6a098c003003e04c402f800b82b6002a0d9d291018a2f2460e899722f902a600c80a9029a031436081a1022600643c9854b03d20874ad4809702fa000c0d69055039e3c8c24d8152835b031461241ab818a1f720d0c0c5221d0536062910f003217ec0a64191803217ec06b80ef179e191c5e3414d81ae2c2c0718647162504b600c80fa821f093407d400d822600640068039818a0272006c27d02920034024802f805e00e2006c049018a00640898c5923b204b4087814d2b9a307c0ac8279029205f40068ce726f206841e7850b032106865e48b1b2971053600c80c518b24764096810f183e056413c817d001a17ec2938faf21ea0a4c874828325cd04b613e817d025a41820a4c019029904b600c811304fa00940be800d04f231640628ad52b9a04b49bc82a10e5e16546d0412d888241f458d83cf0a15003e45581e126cd002e005800e810302042038b94822b1e2c085c02701f502c61368f2e815747fca0e845480a3007c00140458742037c1e84041808201147bc82e91f09011617982ed2069010678084d71e4500ee3b080b10e0e1ad44bd401b80761b2401d92672a8a4b2407f9109021614543b0804506e251cc56686e70cda1b84368801b00460d5414d8e2904a2010423b816b1edd006e028801b17ea38a471183bc80a304548ce83bd149e01f4096403b82920dc402892670fba00ea028c51524ce03fc0a484bb090a55149649109008a0dc43b087dd28e612dc3369007015601440cb87e906122ed40a94149a4ce551425d87110e16499c085891301fe442428a950f0e2a4fec362805f03422f2413b82b51bfe17bc8f8827b0ac605220d0c6c500be03fc8848fa91e9a000c7108f432b3607f20a3d4ab028d01060d084050081069e53f884b1e5d00ee1de803a80573034001801f15090006000802a8337000417d4197800215a2011c001004500a60008028815f000405741578002055a04ec001013901ee000807a8323000431f4179800218a20b7c00104e905ae0008e328297052c4b3415d800219920a9c00111a9053e00081ec8293052c4674147829616fa0a2c14b2009050e0008296807b) (ReplayFast.packedGroup 6 0x6c0a08353003a3aec211877d002a3404370875d126e30641f7843b07e612f46d884bf080602a40a2802a803f01ec00580c50e3e055c68086e10026344ca3984b70eba24dc1a9801d015212ec1dd91a301fe00f429a401d8026002c00e813700f600da00ec01300160314680871f1a261b7c37080871d760314094815704fe02cc2738c3c8027004c04380248027007c009800b022634040aa8ce707722db425e84b70dc21c7c3ae89370776007c15280130052002c0898d0102aa339c1dc84bd1b621b9438f875d126e008400e802500a204740c1401d804e025c7148119003a068a013c123038602b471440218042007c15280130052002c0898d01097a36c40aa8ce708061d740138c190b4600cc09180968067062c4cd873c804f002c0098113097e2b5c00580130226055400f8d010dc21b9467383b9086e05ba010c0130226002c0aa801f16da2a6415280291a0212f46d8871f0042025c091896b273d007e009800b02263404023800b0026044c680815519ce0094043814d004a021c00580fb0026044c680815519ce0d6425e8db1067e12fc38f84eb0dbe1b94a39875d0db6046c8fd8003003e25f4529401f83f6007c19692f6804b002c0098113097e2b5a009c013001601ec3ae80a88037086c0de4013801600e438f804b0026002c64680391a021b8405b918f0035004e25d800b191a0f542cc819d013613145e2400b8d8a00ec00586890d1e1ad4364802504e624c406687dd03d6004c8fd82ac802700943c586e100761ad465d8433004e027c24780130d92009434786b5126200ec00582730fba00cc3c5804f097a36c42d18cbb00aa100c2078ecf008202aa02acc0b178a12447a784431e8d013e01286c900761f7400586b504e6574c65d809f004e1a44247875d098224d4061957b12563b3c8328072804b1cec01d800b004900ee34780550016013c04f810300261a2434886c9097e12ec1ea8db101d600ec07d8c6b0b72046a01dc6e10dc61c24372873b1bea09fc01d881901f5015608186890d1e0452027c48f0d22040c006802700161a3c3ae871d0dca013c47180fb0a5e0a040bd404f801600343ae871d0dc61b9434781392956123c34881030d92027c01380130d12051c087873511be13fc6058ac70a0a0732013c68f0d6a009c49882730f164f2c005804f0102037444e404f804e1ad413993cb00161d740278bcb0879013e013878b0dc61a3c35a89310eba064c8ea897a804f1a44005868f0d12041c00394aa8017002c348848f0321002e005868f0d1202942578027017203ea005c05500ba0294005804f0d121a3c2578107091e02bc009813d09d619e45538a9f01ae05740b98757087e210a027c0550706029405a800b00ba123c05784eb00b2013c00580a500aa017405a838300b2004c09e86890d1e12bc083806500ce2c9402b90bd00d62cda033c3430f9d019606f83a1091e02bc05286150f3e1e948da816d050e223c082825b047e06a4035805707c6057c5f94059891e02bc344868f004e2bf4009813d0d121a3c2578027020e13ac29f885d0f461d2c5768057217a01ac0868b8e80af0d546d588b2809f037c29f885f02da031cb1a400b80ba0154344868f014a12bc01381070c2a13ac0098691091e19e402b800b00e2255c033400b815e04f41c480590132053c06480bb0eae14fc8a480e910ba216403f8833108a20b41ef84a108b211bc21292b5174e002c02740578d121a3c05281070182017424780af00aa1a44344868f014a12bc013861509d6019406a839d070601bc0698067011214fc074875706c221944198e1d085e0f7c02b806906aa521a032c05d091e02bc344868f014a12bc01384eb00ca01aa044c0af01a607e4033406584b6022405181f900c9022612d80891bde0392044c7e310c24b44048406b8d121a440c691f106aa252202ec0550d121a3c05284af004e041c30a84eb00261a44247867901260444035808d017a03e41c480e900ba02e404481350a7e1d5ca4b8859108620b421f845881270154344868f014a041c00980930a2a02541c4813f01de02e636487dc812b1a243478027020e1d042758691091e28bc51b8a3b105e109c519929f0762096c11f818d23e207c4364833a81271a2434780a5095e009c083861509d6123c0498a3d147e28bc51b82150eae258461b8d8501be0252049c0550d121a3c05284af004e041c1c180931512236446d8a5d14ee05445454093840e1a2434780a5095e13ac0498a910a7e217c0b680b881271a2434780a5004e290427580a50c2a2954070820701d90156344868f014a12bc01381070c2a13ac348848f00aa28c40738a6d14b6299410380df012629ac076c7571b2e258461b8095a92e20cc2c08d028127039c28a8a690172490c6c640558d22123c54a8691091e025c344868f014a12bc01381070c2a1c5427580130cf204ec102810b0126025406580e900aa03b429f875710b2210c41683cd289a116202ac0950a2a2e4402a84271e8d042e102801302761a2434780a5004e041c2758691025e145408580df02862f5c0c480c70f6206d20a1c6910d1e1a240528107004e004c09d8515021612bc0a1870b09d60d9c05c878d0f1e46d43d791df036a096c0c2818706f22ec20a1cbd906ce2fa2097c6890d1e029425780d70d22004c2758b130276)))) (q (q (ReplayFast.packedGroup 5 0x1d5c0128a930a0a04ec0ad800e804b2bdc012800b1601009652084a910ba1e8c52095252b1600243a58aec8047001476f816112a22b4200ecd45101a200c3d9838d0a221b5c1b7964d092e1322002c01f00162d2c300800501b22924106801f005a00745a3800b16961804923818f0b06172c30c8617125224b420194270cf62d02002c19b0096001200ec4bf00162d2c00f819b0033012c3008005800a39e200bc177001d004610e819511364d9428e8269057e1cec0088981053201b491f814b003209fa008c0f702962432004c009160e000c0084009802212fc0058b17003e038c0048d2515290026586801f00122c24071800b0086084c1d58a4315d617a401381e28013038c0048011802203d400b81310022068200bc0170016056200bc01f16264964432880f05362c1c4608d77001600440068017004a096200bcb1b0023005c0118b07003a0044589800d001600a406580f11f42488c1c0802501e500a60088aeb003a2c4c00f8023160e085c8ed8865101e23046bb801700160034013cde3004b0cfc957826918d61ce416181d9029609fa00bc0171529008e14d801115d500762808b1280232c4c2808281002204c2003d1db10b246d4432861d24be36ec3ab8c3712c2477c447818106c20d8c022800702ea0d343fa8d228023007c30e80171626002c00880f101ce08442e54011803e18741d08b130eae085492c896110ba21646cb925f0fe246d42c091df111e17842d38a952b9a562c19f8a4302d6004401a8b02802f038c589801712b2007a00bcaeb00160a6c5838b130416007c28291db10ca203c6a28b168023171c48c891d26990026521820d01be1874005800300be2c1c00480110c0e2f4a008c19f233e5272004c003160e002c52180df003a067c3c691b50976477c300801117c9000e3ee84bf0096018c25d8003033a0f5c04d83d5002e159408440038d7a002c1ab86c90f26012c00480c504461db4001812d0046047c0128fd9233a30346e18196804b17d48c74023a34610dc4bd4003818a025c2928023234613340014023812e02fc13b8cd30162187c1e78074800726644c58002800f187406f83a100c2022a002c1130046001c042802300860014a7b802e800b003400580c5009a1d9c16887dd061e00140188078800f001c011c00b0291001e0628007008601341878d11005d001e062800d0fba1844304800d0ec2012412a802f00b6001a010c20f076e20243d1894f26bd00260048022803f002406b401d8012313a00dc0090c990056004887280270024099400b8016004c00a8121026e027468c8063014203ea00ac01300160314a39801f02a6) (q (ReplayFast.packedGroup 4 0x46d401883452446000459d8127000e334c09885230502003c00b8aab152e18042e5818f0572185c4549028802f031c00b8c22801f00b4006801f200218045558b6b018e003a003c25b04d2477c0124001803600141078015034a00b40058031244600bc00f8001000e0094004833f068a00cc01186a703b2033c0068035051609ac4598145268500d635381d9019e09fa019c02d003e43140ca851d04d24abc44d8b2903321b543978601057a1c042e08679022d000600d80050016083c00a8031005a00bc0048001025614740984031803e00b48ed8865101e527c0024015805e002400d8005041e002c00f801516fa02440168d25026215d45538703032a147413483731dbe2c9415594c11182057c39587ee805f006c002820f0016007c168802d005e00545be82b70ae900be4ab8004804f0a6c012401b804e006a015c29b12e6009200dc0050036295404788d1119a007c0058a59256e28b4240949510be448416b886f02a20094686851d02ce10a4526401b8036009e14d80268037002c002801b22420b5c52c801f011e3494015401b811e084c52c801f003600b42ba402b945a00a60088130804f002c00f800314aa009c012861d0b962962007c5050276003a013c2150422023a012c131004a000c57e402582622bdc52080e5003e) (ReplayFast.packedGroup 3 0x203400a801115550056002801b041e001c009c01f005a17da003c13100360014107800b003e23dc59d8269000e004c1c68a970c020d140af94c1293e10843958809153e1fc419280768027002c47b8b3b026209a40038d0d001e001400f8ad101fa059c5b04011805a24ea007c00b0106006c002820f003e029c098800f24fe201c436801102e20352008c0831a1a004c96a8052801f002c0028001001e04c4041838b00220492007c13100360014005808301b6083c0538285003a061c007401180220022007c0531a1a0352003c2b90fe607c41b94001802a00bc004800d00360014107801f0eb2002c01691db10b2))) (q (ReplayFast.packedGroup 2 0x440098001097e0014008838b00120e0400080070016003c0148b2c801f0044007801b00fa006400f40118002001c0078767000a002c00d813100220cfc1a38ad109760024353851d007e12fc0ec8b5701a24ddc0bc4011803e1d6400884bf16ad004603e8020800f003c00d8005041e002c00f800724fe) (q (ReplayFast.packedGroup 1 0xc080800d0002024414d8004800f002c0008003001a2df4016801f0106009c92c8859236a30dc56991de800b181c01240038006000600d8005041e) (ReplayFast.packedGroup 0 0x14003801b00060404000802b003d001600f80070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34704 : (runProg 6 (evenMask 217) (s34704,get4 s34704 0) p34704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,Z7484,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4810,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨(R u38 Z2767 38),Z6706,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z164 u20 20),Z3823,(R Z7709 u94 94),(R Z164 u20 20)⟩,⟨Z1129,(R Z5007 u76 76),Z1129,Z1129⟩,⟨Z2128,Z6042,Z2128,Z2128⟩,⟨(R Z2988 u60 60),Z6880,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R Z375 u40 40),Z4158,Z7841,(R Z375 u40 40)⟩,⟨Z1324,(R (R Z5221 u20 20) u84 84),Z1324,Z1324⟩,⟨(R u38 Z2359 38),(R Z6222 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,(R Z7049 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z590 u44 44),Z4516,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,Z5418,Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z6522 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z7240 u82 82) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z7615 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4853,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z1864 108),(R Z5768 u106 106),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2826 63),(R (R Z6741 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,Z7740,(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2159 u44 44),Z6078,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6913 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4202 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1356,Z1356⟩,⟨(R Z2397 u106 106),Z6292,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3229 u94 94),Z7108,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4638,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5514 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),Z6562,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3433,(R Z7263 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,Z7648,(R u1 Z44 1)⟩,⟨Z934,(R (R (R Z4922 u20 20) u76 76) u84 84),Z934,Z934⟩,⟨(R u38 Z1931 38),Z5958,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6817,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z251 38),Z4018,Z7766,(R u38 Z251 38)⟩,⟨Z1268,Z5127,Z1268,Z1268⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z6130,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R u124 (R u108 Z3109 108) 124),(R Z6986 u94 94),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨Z480,(R (R Z4232 u20 20) u84 84),Z480,Z480⟩,⟨Z1395,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨(R Z2477 u44 44),Z6412,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),Z7136,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R (R (R Z4734 u20 20) u76 76) u84 84),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5538,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z6603 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3491,(R Z7291 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7683,(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R Z4968 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2019,(R (R Z6002 u40 40) u104 104),Z2019,Z2019⟩,⟨(R u49 Z2930 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),(R (R Z7802 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1296,(R Z5175 u106 106),Z1296,Z1296⟩,⟨Z2342,(R Z6186 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z7014,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4406,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1455,(R (R Z5291 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4765,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R Z5569 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2707 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7376,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z7577,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4816,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1828,(R Z5688 u106 106),Z1828,Z1828⟩,⟨(R u86 Z2788 86),Z6713,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z174,Z3831,(R (R (R Z7716 u40 40) u94 94) u104 104),Z174⟩,⟨(R Z1154 u24 24),(R Z5032 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6058 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z2992 124),Z6891,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4174,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1337 u94 94),(R (R Z5225 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2363 38),Z6244,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3208,(R (R Z7061 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),Z4538,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R Z5424 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2546 49),Z6534,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R (R Z7247 u82 82) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7628,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1874 38),(R Z5817 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2841 127),Z6747,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z218,Z3885,Z7747,Z218⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5070 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2212 u44 44),Z6094,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6921 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4209 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5246 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z7117,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z679,(R Z4658 u106 106),Z679,Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5521,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z6570,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3439,(R Z7270 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7659,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1941 38),Z5968,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2886,(R (R Z6822 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R Z268 u22 22),Z4038,(R (R Z7776 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1283,Z5135,Z1283,Z1283⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨(R u124 (R u108 Z3113 108) 124),(R (R Z6994 u40 40) u104 104),(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨Z484,(R (R Z4240 u20 20) u84 84),Z484,Z484⟩,⟨(R Z1415 u20 20),(R (R Z5265 u20 20) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u108 Z2493 108),(R (R Z6422 u40 40) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3261 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,(R Z4743 u76 76),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2672 u20 20) u60 60),Z6618,(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3498,(R Z7332 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R Z4974 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2027 u104 104),Z6008,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z6847,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u76 76),(R (R Z7819 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1300,Z5189,Z1300,Z1300⟩,⟨Z2347,(R Z6194 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4424,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7216 u82 82) u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4772 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,Z5578,Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,(R (R Z7381 u40 40) u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7586 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4822,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1847,(R Z5710 u106 106),Z1847,Z1847⟩,⟨(R u86 Z2797 86),Z6723,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z190 u84 84),Z3848,(R Z7722 u94 94),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R Z5051 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2143,Z6064,Z2143,Z2143⟩,⟨(R u124 Z3004 124),(R Z6901 u82 82),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u88 Z393 88),Z4186,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5230 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2367,Z6260,Z2367,Z2367⟩,⟨Z3215,Z7095,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R Z4561 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1521 u22 22),Z5454,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2550 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R Z7251 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7634 u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4907 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z5846 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3978,(R (R Z7752 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1256,Z5104,Z1256,Z1256⟩,⟨(R u108 Z2219 108),(R Z6102 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),(R Z6971 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4216 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6334,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7122 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨(R Z1628 u24 24),Z5527,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,Z7666,(R Z87 u82 82)⟩,⟨(R Z964 u84 84),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5986 u94 94),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u88 Z2900 88),(R Z6830 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z284,(R (R (R Z4055 u20 20) u76 76) u84 84),(R (R Z7781 u40 40) u104 104),Z284⟩,⟨Z1288,Z5144,Z1288,Z1288⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6999,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4252 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1421,(R (R Z5271 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u49 Z2511 49),Z6442,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4751 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1736,Z5548,Z1736,Z1736⟩,⟨(R u124 Z2681 124),(R (R Z6630 u40 40) u104 104),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3505,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7696 u94 94),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R Z4981 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2084,Z6022,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6861,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4124 u20 20) u84 84),(R (R Z7827 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1304,(R (R Z5211 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2351,(R Z6202 u82 82),Z2351,Z2351⟩,⟨Z3175,Z7032,Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),Z4448,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R (R Z5300 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2533 113),Z6492,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7224 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,(R Z5591 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2738 113),Z6662,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7442 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7598 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4838,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,(R Z5734 u106 106),Z1854,Z1854⟩,⟨(R u63 Z2811 63),(R Z6731 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z194,Z3866,(R Z7731 u94 94),Z194⟩,⟨Z1181,(R (R Z5061 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2153,(R (R Z6073 u40 40) u104 104),Z2153,Z2153⟩,⟨Z3018,(R Z6907 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4197 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,(R (R Z5235 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2384,(R (R Z6268 u40 40) u104 104),Z2384,Z2384⟩,⟨(R Z3225 u94 94),Z7101,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4576,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z6548,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z7256 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R Z7642 u94 94),(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4914 u76 76) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1922 u102 102),Z5915,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,Z6784,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3998,Z7758,(R u65 Z238 65)⟩,⟨Z1262,Z5111,Z1262,Z1262⟩,⟨(R u108 Z2273 108),Z6112,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6978,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z471,(R (R (R Z4228 u20 20) u84 84) u106 106),Z471,Z471⟩,⟨Z1390,(R (R Z5255 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6402,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4712,Z695,Z695⟩,⟨(R u88 Z1649 88),Z5532,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2634 113),Z6596,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7282 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R (R Z7671 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z969,(R (R (R Z4936 u20 20) u76 76) u84 84),Z969,Z969⟩,⟨(R Z2001 u40 40),Z5994,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2914 49),(R Z6836 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4089 u76 76),(R (R Z7797 u40 40) u104 104),(R Z295 u102 102)⟩,⟨Z1292,Z5156,Z1292,Z1292⟩,⟨Z2338,(R Z6172 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z7006,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4372,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5285 u20 20) u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2517 49),(R Z6452 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3273 63),Z7167,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4757,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1761 u102 102),Z5563,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2690 124),(R (R Z6639 u40 40) u104 104),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3521,Z7361,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z148,Z3800,(R Z7702 u94 94),Z148⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5001 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2108,Z6032,Z2108,Z2108⟩,⟨Z2965,(R (R Z6867 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4140,(R (R Z7831 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1308,(R (R Z5216 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2355,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2355,Z2355⟩,⟨Z3194,(R Z7040 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z582,Z4470,Z582,Z582⟩,⟨(R Z1497 u94 94),(R (R Z5306 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z7234 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4781 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,Z5640,Z1812,Z1812⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R (R Z7454 u40 40) u104 104),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7487,(R u1 Z4 1)⟩,⟨Z758,Z4813,Z758,Z758⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨(R Z2775 u22 22),Z6707,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z165 u20 20),Z3826,(R (R (R Z7712 u40 40) u94 94) u104 104),(R Z165 u20 20)⟩,⟨Z1141,(R Z5008 u76 76),Z1141,Z1141⟩,⟨(R Z2130 u106 106),Z6050,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2989 u60 60),Z6882,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4164 u106 106),Z7850,(R (R Z376 u24 24) u40 40)⟩,⟨Z1330,(R (R Z5222 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2360,(R Z6228 u82 82),Z2360,Z2360⟩,⟨Z3199,(R Z7050 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z591 u44 44),(R Z4525 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,Z5420,Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R Z6527 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R (R Z7616 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z4854,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1867 u104 104),(R Z5769 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2834 127),Z6742,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R (R Z7741 u40 40) u104 104),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5067 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2162 u44 44),Z6080,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6914 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4204 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5241 u20 20) u84 84),Z1364,Z1364⟩,⟨(R Z2398 u102 102),Z6302,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4640,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5516,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6564,Z2594,Z2594⟩,⟨Z3434,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7650,(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z4923 u20 20) u76 76) u84 84),Z935,Z935⟩,⟨(R u38 Z1932 38),Z5960,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6818 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z4030,Z7767,(R u38 Z256 38)⟩,⟨Z1273,Z5128,Z1273,Z1273⟩,⟨Z2295,Z6132,Z2295,Z2295⟩,⟨(R u124 Z3110 124),(R Z6991 u94 94),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z481,(R (R Z4234 u20 20) u84 84),Z481,Z481⟩,⟨Z1397,(R (R Z5262 u20 20) u84 84),Z1397,Z1397⟩,⟨(R Z2478 u40 40),Z6414,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,(R Z4736 u76 76),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5539,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R Z6604 u40 40) u104 104),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3493,(R Z7292 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7684,(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),(R Z4969 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2022,(R (R Z6003 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u49 Z2932 49),Z6842,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4100 u76 76),Z7813,(R u15 Z314 15)⟩,⟨Z1297,(R Z5177 u106 106),Z1297,Z1297⟩,⟨Z2343,(R Z6188 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7015,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4410,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1456,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1456,Z1456⟩,⟨(R u113 Z2526 113),Z6462,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4769 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R Z5571 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2713 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,(R (R Z7377 u40 40) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7578 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4818,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1834,(R Z5689 u106 106),Z1834,Z1834⟩,⟨Z2790,(R Z6714 u82 82),Z2790,Z2790⟩⟩,⟨⟨Z180,Z3832,(R (R (R Z7717 u40 40) u94 94) u104 104),Z180⟩,⟨(R u88 Z1156 88),(R Z5033 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R Z6059 u94 94),Z2135,Z2135⟩,⟨(R u124 Z2995 124),(R (R Z6894 u40 40) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4176,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1338 u82 82),(R (R Z5227 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,Z6248,Z2364,Z2364⟩,⟨Z3209,Z7062,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),Z4542,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,Z5426,Z1513,Z1513⟩,⟨(R u49 Z2547 49),Z6536,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7248 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7629,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4898,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1879 38),(R Z5819 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2846 127),(R Z6751 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R (R Z7748 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5072 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6096,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4210 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5247 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6322 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7118 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z683,(R Z4660 u106 106),Z683,Z683⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3446,(R Z7271 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R Z7660 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z960,(R (R (R Z4927 u20 20) u76 76) u84 84),Z960,Z960⟩,⟨(R u38 Z1942 38),Z5970,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2889 88),Z6823,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z275,(R Z4052 u76 76),(R (R Z7778 u40 40) u104 104),Z275⟩,⟨Z1285,Z5137,Z1285,Z1285⟩,⟨Z2319,(R (R Z6142 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6995,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨Z485,(R (R Z4242 u20 20) u84 84),Z485,Z485⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z5267 u20 20) u84 84),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R Z2504 u104 104),(R (R Z6423 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3262 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z715,(R (R Z4744 u76 76) u106 106),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u20 20) u60 60),Z6622,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3500,(R (R Z7336 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R Z7691 u94 94),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R Z4975 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2028 u104 104),Z6014,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4112 u76 76),(R (R Z7820 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1301,(R (R Z5208 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2348,(R Z6196 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4426,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6482,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R Z7217 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4773 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z5581,Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,Z7387,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7587 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4823,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1848,Z5716,Z1848,Z1848⟩,⟨(R Z2800 u102 102),(R (R Z6724 u40 40) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3849,(R Z7727 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2144,Z6066,Z2144,Z2144⟩,⟨(R u124 Z3006 124),(R Z6904 u82 82),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4188,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1343,(R (R Z5231 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z6264,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3217,(R Z7096 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R Z4564 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1522 u22 22),Z5456,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2551 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7253 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4909 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5849 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6761 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3980,(R (R Z7753 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1257,Z5105,Z1257,Z1257⟩,⟨(R u108 Z2223 108),(R Z6104 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3099 124),Z6972,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4222 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5252 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7124 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨Z1629,Z5528,Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z6580,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R Z7667 u40 40) u104 104),Z88⟩,⟨(R Z965 u84 84),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5988 u94 94),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u88 Z2903 88),(R Z6831 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4056 u20 20) u76 76) u84 84),Z7785,(R u86 Z285 86)⟩,⟨Z1289,Z5145,Z1289,Z1289⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨(R u124 Z3119 124),Z7000,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4320,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1424 124),(R (R Z5273 u20 20) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2514 49),Z6444,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z7159,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4753,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨(R u124 Z2684 124),(R (R Z6631 u40 40) u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3506,(R Z7351 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7697 u94 94),Z139⟩,⟨(R u86 Z1059 86),(R (R Z4984 u76 76) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2104,Z6026,Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4132,(R (R Z7828 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1305,(R (R Z5212 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2352,(R Z6204 u82 82),Z2352,Z2352⟩,⟨Z3177,Z7034,Z3177,Z3177⟩⟩,⟨⟨Z567,Z4452,Z567,Z567⟩,⟨(R Z1494 u94 94),(R (R Z5302 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6494 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7226 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4778 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1801,Z5594,Z1801,Z1801⟩,⟨(R u113 Z2739 113),Z6668,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7444,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7604,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4842 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z1858 108),(R Z5737 u106 106),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7732 u94 94),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5062 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2154,(R (R Z6074 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R Z6909 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4198 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1350,(R (R Z5236 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2390,Z6272,Z2390,Z2390⟩,⟨(R Z3226 u94 94),Z7104,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4588,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5509,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),Z6554,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7257 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,Z7644,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R Z4916 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,Z5918,Z1923,Z1923⟩,⟨Z2870,(R (R Z6786 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z4002,Z7763,(R u65 Z239 65)⟩,⟨Z1264,Z5112,Z1264,Z1264⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6118,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3106 124),Z6980,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z472,(R (R Z4229 u20 20) u84 84),Z472,Z472⟩,⟨Z1392,(R (R Z5257 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7131,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,Z4720,Z696,Z696⟩,⟨(R Z1655 u94 94),Z5534,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2635 113),Z6598,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7288 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R (R Z7672 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1023,(R Z4952 u76 76),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z5996,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6837 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R Z4091 u76 76),(R (R Z7799 u40 40) u104 104),Z300⟩,⟨Z1293,(R Z5165 u106 106),Z1293,Z1293⟩,⟨Z2339,(R Z6174 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3139 63),Z7008,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4384,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1447,(R (R Z5286 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6454,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z7169,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4761 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1762 u106 106),(R Z5566 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2696 u84 84),(R (R Z6640 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3522,(R (R Z7363 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z150,Z3809,(R Z7704 u94 94),Z150⟩,⟨(R u86 Z1112 86),(R Z5002 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2109,(R Z6034 u82 82),Z2109,Z2109⟩,⟨Z2971,(R (R Z6868 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R (R Z7832 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1311,(R (R Z5217 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u38 Z2356 38),(R Z6210 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,(R Z7043 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z587 u44 44),Z4498,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,(R (R Z5307 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3335,(R Z7237 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4783 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,Z5653,Z1813,Z1813⟩,⟨Z2753,Z6698,Z2753,Z2753⟩,⟨Z3593,Z7458,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7567 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z4814,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,(R Z5665 u106 106),Z1821,Z1821⟩,⟨Z2781,Z6710,Z2781,Z2781⟩⟩,⟨⟨(R Z166 u20 20),Z3829,(R (R (R Z7714 u40 40) u94 94) u104 104),(R Z166 u20 20)⟩,⟨Z1142,(R Z5011 u76 76),Z1142,Z1142⟩,⟨(R Z2131 u106 106),Z6054,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,Z6883,Z2990,Z2990⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4168,Z7852,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5223 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2361,(R Z6230 u82 82),Z2361,Z2361⟩,⟨Z3200,(R Z7052 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4527 u106 106),Z618,Z618⟩,⟨Z1507,Z5421,Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R Z6530 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R (R Z7244 u82 82) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R (R Z7617 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z810 u76 76),Z4855,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R Z5770 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z6744,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3880,Z7744,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5068 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6915 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4206 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5243 u20 20) u84 84),Z1366,Z1366⟩,⟨(R (R Z2399 u102 102) u106 106),Z6310,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z7112,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5517,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6566,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3436,(R Z7266 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7651,(R u65 Z62 65)⟩,⟨(R Z939 u20 20),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z1933 38),(R Z5962 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6819,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z4034,Z7768,(R u38 Z260 38)⟩,⟨Z1274,(R Z5131 u106 106),Z1274,Z1274⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6992,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨Z482,(R (R Z4236 u20 20) u84 84),Z482,Z482⟩,⟨Z1400,(R (R Z5263 u20 20) u84 84),Z1400,Z1400⟩,⟨(R (R Z2479 u40 40) u44 44),Z6416,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),Z7141,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,(R Z4737 u76 76),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u20 20),Z6608,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3495,Z7297,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7688 u94 94),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R Z4971 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z6004 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6844,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4104 u76 76),Z7816,(R u15 Z315 15)⟩,⟨Z1298,Z5183,Z1298,Z1298⟩,⟨Z2344,(R (R Z6190 u82 82) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4412,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4770 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,Z5576,Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R (R Z7379 u40 40) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4819 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5692 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u86 Z2792 86),Z6721,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3842,(R Z7719 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2141,(R Z6060 u94 94),Z2141,Z2141⟩,⟨Z2998,Z6895,Z2998,Z2998⟩⟩,⟨⟨(R u88 Z385 88),Z4178,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u38 Z2365 38),(R Z6252 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3211,Z7067,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5427,Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z6540,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7631,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1887,(R Z5839 u106 106),Z1887,Z1887⟩,⟨(R u127 Z2847 127),(R Z6754 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3907 u20 20) u84 84),(R (R Z7750 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1236,Z5102,Z1236,Z1236⟩,⟨(R u108 Z2217 108),Z6098,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),(R Z6960 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4211 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R (R Z5248 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6323 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7120 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R Z4664 u106 106),Z688,Z688⟩,⟨Z1619,Z5524,Z1619,Z1619⟩,⟨(R u113 Z2621 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7663,(R u65 Z68 65)⟩,⟨Z961,(R (R (R Z4929 u20 20) u76 76) u84 84),Z961,Z961⟩,⟨(R u38 Z1943 38),Z5978,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2892 88),Z6828,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4053 u20 20) u76 76) u84 84),(R (R Z7779 u40 40) u104 104),(R u86 Z276 86)⟩,⟨Z1286,Z5138,Z1286,Z1286⟩,⟨Z2326,(R (R Z6143 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u124 Z3115 124),Z6997,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z491,(R (R Z4244 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1418 u20 20) u60 60),(R (R Z5269 u20 20) u84 84),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4747 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨(R u124 Z2678 124),Z6626,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3501,(R Z7343 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7693 u94 94),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R Z4976 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2029,Z6016,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6855,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4120 u76 76),(R (R Z7821 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1302,(R (R Z5209 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2349,(R Z6198 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4432,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5298 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6486,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4774 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,Z5583,Z1796,Z1796⟩,⟨(R u113 Z2732 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,Z7396,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7590 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4825,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z1852 108),(R Z5725 u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2806,Z6728,Z2806,Z2806⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3854,(R Z7729 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z5059 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨Z3009,(R Z6905 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4194 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1344,(R (R Z5232 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2377,(R (R Z6266 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3220,Z7097,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),Z4568,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),Z5458,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2568 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R Z7254 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z7639 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4910 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1919 u102 102),Z5865,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6763 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3982 u20 20) u84 84),Z7755,(R u65 Z233 65)⟩,⟨Z1259,(R Z5108 u106 106),Z1259,Z1259⟩,⟨(R u108 Z2224 108),Z6108,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6974,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z455,(R (R Z4224 u20 20) u84 84),Z455,Z455⟩,⟨Z1388,(R (R Z5253 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6344,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7127 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4696,Z693,Z693⟩,⟨(R Z1630 u24 24),Z5529,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R (R Z7669 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5990,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2906 u104 104),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4076 u76 76),Z7795,(R u86 Z287 86)⟩,⟨Z1290,Z5147,Z1290,Z1290⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨Z3124,(R (R Z7002 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4340,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 Z1427 124),(R (R Z5274 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2515 49),Z6448,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z7160,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4754,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5559 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2685,(R (R Z6632 u40 40) u104 104),Z2685,Z2685⟩,⟨Z3517,(R (R Z7355 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R (R (R Z7698 u40 40) u94 94) u104 104),Z141⟩,⟨Z1075,(R Z4991 u76 76),Z1075,Z1075⟩,⟨Z2105,Z6028,Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4136,(R (R Z7829 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1306,(R (R Z5214 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u38 Z2353 38),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3186,Z7035,Z3186,Z3186⟩⟩,⟨⟨Z573,Z4458,Z573,Z573⟩,⟨(R Z1495 u94 94),(R (R Z5303 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6498 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z7227 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4779 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5598,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6670,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3581,(R (R Z7446 u40 40) u104 104),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7611,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4851,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1859 108),Z5749,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2815 63),(R Z6737 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R (R Z7734 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5063 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2155,(R (R Z6075 u40 40) u104 104),Z2155,Z2155⟩,⟨(R u63 Z3035 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4199 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1351,(R (R Z5237 u20 20) u84 84),Z1351,Z1351⟩,⟨(R (R Z2395 u102 102) u106 106),Z6280,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3227 u94 94),Z7106,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4628,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5510,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z6556,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R (R Z7645 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z889 u22 22),(R Z4917 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1929 38),Z5954,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u40 40),Z6790,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z244,Z4006,Z7764,Z244⟩,⟨Z1265,Z5114,Z1265,Z1265⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6124,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z6982 u94 94),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z475,(R (R Z4230 u20 20) u84 84),Z475,Z475⟩,⟨Z1393,(R (R Z5258 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6408 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),Z7133,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,Z4726,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6600,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R Z7289 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,Z7674,(R u1 Z100 1)⟩,⟨Z1038,(R Z4958 u76 76),Z1038,Z1038⟩,⟨Z2015,Z5998,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6839,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4092 u76 76),(R (R Z7800 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1294,(R Z5173 u106 106),Z1294,Z1294⟩,⟨Z2340,(R Z6182 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4393 u106 106),Z512,Z512⟩,⟨Z1452,(R (R Z5288 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2519 49),Z6456,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7171,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4762,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5567 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,(R (R Z6642 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3524,Z7369,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3813,(R (R (R Z7705 u40 40) u94 94) u104 104),Z159⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5004 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2121,(R Z6036 u82 82),Z2121,Z2121⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨Z349,Z4146,Z7837,Z349⟩,⟨Z1317,(R (R Z5218 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u38 Z2357 38),(R Z6212 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z588 u44 44),Z4502,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R (R Z5309 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u113 Z2540 113),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3341,(R (R Z7238 u82 82) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z753 79),Z4799,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,(R Z5656 u106 106),Z1814,Z1814⟩,⟨(R u38 Z2756 38),Z6702,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3598,(R (R Z7470 u40 40) u104 104),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R (R Z7571 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4815,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u86 Z2783 86),Z6712,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z167 u20 20),Z3830,(R (R (R Z7715 u40 40) u94 94) u104 104),(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),(R (R Z5029 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),Z6056,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2991 u60 60),(R Z6884 u82 82),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4172,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5224 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u38 Z2362 38),(R Z6232 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,Z7058,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4534,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5423,Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R Z6532 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3370,(R (R Z7246 u82 82) u94 94),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7622,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4856,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5773 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),Z6746,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,Z7746,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5069 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2211 u44 44),Z6092,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6916 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4208 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5244 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2400 u102 102) u106 106),Z6312,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3237 63),Z7114,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z677,(R Z4656 u106 106),Z677,Z677⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5520,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6568,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z7268 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R (R Z7653 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1934 38),(R Z5964 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6820,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z4036,(R (R Z7769 u40 40) u104 104),(R u38 Z262 38)⟩,⟨Z1282,Z5134,Z1282,Z1282⟩,⟨Z2316,Z6138,Z2316,Z2316⟩,⟨(R u124 Z3112 124),Z6993,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z483,(R (R Z4238 u20 20) u84 84),Z483,Z483⟩,⟨Z1406,(R (R Z5264 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u108 Z2492 108),Z6420,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3260 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,(R Z4740 u76 76),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5543,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2671 u20 20) u60 60),Z6616,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3496,Z7322,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7689 u94 94),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R (R Z4972 u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),Z6006,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),Z6846,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4106 u76 76),Z7817,(R u15 Z318 15)⟩,⟨Z1299,Z5186,Z1299,Z1299⟩,⟨Z2345,(R (R Z6192 u82 82) u94 94),Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4422,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R (R Z6467 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7215 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4771 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,Z5577,Z1788,Z1788⟩,⟨Z2724,(R (R Z6648 u40 40) u104 104),Z2724,Z2724⟩,⟨Z3553,(R (R Z7380 u40 40) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z7584 u94 94),(R u1 Z14 1)⟩,⟨(R u15 Z764 15),Z4821,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1846 108),Z5704,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u86 Z2794 86),Z6722,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z189 u76 76),Z3847,(R Z7720 u94 94),(R Z189 u76 76)⟩,⟨(R u88 Z1159 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2142,Z6062,Z2142,Z2142⟩,⟨(R u124 Z3002 124),Z6900,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4180,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5229 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u38 Z2366 38),Z6256,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3214,(R (R Z7075 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z643,Z4560,Z643,Z643⟩,⟨Z1519,Z5451,Z1519,Z1519⟩,⟨(R u49 Z2549 49),(R (R Z6541 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z7633 u94 94),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z5843 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R Z6755 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),(R (R Z7751 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1248,Z5103,Z1248,Z1248⟩,⟨(R u108 Z2218 108),Z6100,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4212 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R (R Z5250 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6326,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨(R Z1627 u24 24),(R Z5525 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,Z7665,(R u65 Z70 65)⟩,⟨Z962,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z962,Z962⟩,⟨(R u38 Z1944 38),Z5982,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2898 88),(R Z6829 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7780 u40 40) u104 104),(R u86 Z281 86)⟩,⟨Z1287,(R Z5141 u106 106),Z1287,Z1287⟩,⟨Z2327,(R (R Z6144 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6998,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨Z502,(R (R Z4250 u20 20) u84 84),Z502,Z502⟩,⟨(R (R Z1420 u20 20) u60 60),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u49 Z2510 49),Z6438,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R Z7156 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z719,(R Z4748 u76 76),Z719,Z719⟩,⟨(R u38 Z1723 38),Z5547,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2679,Z6628,Z2679,Z2679⟩,⟨Z3503,(R Z7344 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7694 u94 94),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R Z4978 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4122 u20 20) u84 84),(R (R Z7822 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1303,(R (R Z5210 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u38 Z2350 38),(R Z6200 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z5299 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6490,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7223 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4776 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1797,Z5587,Z1797,Z1797⟩,⟨(R u113 Z2733 113),Z6658,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7596,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4827,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z1853 108),(R Z5733 u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2808 63),Z6729,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3861,(R Z7730 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1168,(R (R Z5060 u20 20) u84 84),Z1168,Z1168⟩,⟨Z2146,Z6070,Z2146,Z2146⟩,⟨(R Z3016 u106 106),(R (R Z6906 u82 82) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z406,(R (R Z4196 u20 20) u84 84),Z406,Z406⟩,⟨Z1345,(R (R Z5234 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2378,(R (R Z6267 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3224,(R (R Z7100 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),Z4572,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u22 22),Z5459,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2569 113),Z6546,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R Z7255 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R Z7640 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4913 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1920 u102 102),Z5890,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6783,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3984 u20 20) u84 84),Z7756,(R u65 Z237 65)⟩,⟨Z1260,Z5110,Z1260,Z1260⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨(R u124 Z3101 124),(R (R Z6975 u40 40) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z459,(R (R (R Z4226 u20 20) u84 84) u106 106),Z459,Z459⟩,⟨Z1389,(R (R Z5254 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6346,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z7128,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4710,Z694,Z694⟩,⟨(R Z1631 u24 24),Z5531,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z6590,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,(R Z7279 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R (R Z7670 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨Z2912,(R Z6835 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z290 86),(R Z4084 u76 76),Z7796,(R u86 Z290 86)⟩,⟨Z1291,(R Z5150 u106 106),Z1291,Z1291⟩,⟨Z2331,Z6168,Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z7003,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4360,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 Z1433 124),(R (R Z5276 u20 20) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2516 49),(R Z6450 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3272 63),Z7162,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4755,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5561,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u124 Z2687 124),(R (R Z6638 u40 40) u104 104),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3519,Z7356,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3799,(R Z7701 u94 94),Z146⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4994 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2107,Z6030,Z2107,Z2107⟩,⟨Z2961,(R (R Z6866 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R (R Z7830 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1307,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1307,Z1307⟩,⟨Z2354,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2354,Z2354⟩,⟨Z3192,Z7036,Z3192,Z3192⟩⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨(R Z1496 u94 94),(R (R Z5304 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2536 113),(R Z6500 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4780 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R Z5610 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3582,Z7450,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7614 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4852 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1860,Z5751,Z1860,Z1860⟩,⟨(R u63 Z2820 63),Z6738,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7735,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5065 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2156,(R (R Z6076 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6911 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4200 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1355,(R (R Z5239 u20 20) u84 84),Z1355,Z1355⟩,⟨(R (R Z2396 u102 102) u106 106),Z6288,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3228 u94 94),(R Z7107 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5511,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6558,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7262 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,Z7646,(R u1 Z43 1)⟩,⟨Z917,(R Z4918 u76 76),Z917,Z917⟩,⟨(R u38 Z1930 38),Z5956,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u24 24),(R (R Z6811 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,Z4012,Z7765,Z247⟩,⟨Z1267,(R Z5120 u106 106),Z1267,Z1267⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6128 u94 94),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3108 124),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z478,(R (R Z4231 u20 20) u84 84),Z478,Z478⟩,⟨Z1394,(R (R Z5260 u20 20) u84 84),Z1394,Z1394⟩,⟨(R (R Z2476 u40 40) u44 44),Z6410,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),Z7134,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R Z4733 u76 76),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R (R Z6602 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3489,(R Z7290 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7677,(R u1 Z104 1)⟩,⟨Z1043,(R Z4967 u76 76),Z1043,Z1043⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z6840,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4096 u76 76) u106 106),(R (R Z7801 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1295,(R Z5174 u106 106),Z1295,Z1295⟩,⟨Z2341,(R Z6184 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z7012,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4395 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1453,(R (R Z5289 u20 20) u84 84),Z1453,Z1453⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7172,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4764,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5568 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R (R Z7370 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3817,(R Z7708 u94 94),(R Z162 u20 20)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5005 u76 76) u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨(R Z2987 u60 60),Z6873,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z353,Z4152,Z7839,Z353⟩,⟨Z1318,(R (R Z5219 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2358,(R Z6218 u82 82),Z2358,Z2358⟩,⟨Z3197,(R Z7047 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z589 u44 44),Z4510,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1503,(R (R Z5311 u20 20) u84 84),Z1503,Z1503⟩,⟨Z2541,(R Z6512 u94 94),Z2541,Z2541⟩,⟨Z3351,(R (R Z7239 u82 82) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z4802,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u38 Z2765 38),Z6705,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3601,(R (R Z7471 u40 40) u104 104),Z3601,Z3601⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34704 ok34704)
