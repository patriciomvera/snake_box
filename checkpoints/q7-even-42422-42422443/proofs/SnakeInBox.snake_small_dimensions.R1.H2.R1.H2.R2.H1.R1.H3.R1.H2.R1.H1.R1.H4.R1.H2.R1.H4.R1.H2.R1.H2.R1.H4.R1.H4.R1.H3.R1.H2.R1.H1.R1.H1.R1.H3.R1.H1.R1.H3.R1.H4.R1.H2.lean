import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s17551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848738104918074) (lf 57349) (lf 57349)) (node (lf 15906349229) (lf 131949717749812) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 9002902928456405270596) (lf 1744981) (lf 1744981)) (lf 1153058410315186360)) (node (node (lf 3154255887) (lf 7822203192758487072784) (lf 3154255887) (lf 3154255887)) (node (lf 16711688377) (lf 12818939916) (lf 16711688377) (lf 16711688377)) (lf 121510666338460) (lf 3326217)) (node (node (lf 12550643867) (lf 1116978477548339228) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 7748479264659274694668) (lf 565315) (lf 565315)) (lf 108807751488355205353373736) (lf 3457357)) (node (node (lf 15369347241) (lf 1116987273641361452) (lf 15369347241) (lf 15369347241)) (node (lf 1053955576127045770) (lf 13288210502) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 141303419347177) (lf 878287698908119056))) (node (node (node (lf 1543577607) (lf 954873085252239432) (lf 1543577607) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 7822284280641524072506) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482325) (lf 8707854102468317904964) (lf 16443482325) (lf 16443482325)) (lf 68726792364093)) (node (node (lf 10035389073414974177288) (lf 819734305340571664) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1548349) (lf 16376389748) (lf 1548349) (lf 1548349)) (lf 1925349) (lf 3326247)) (node (node (lf 12684861595) (lf 8855337961075482624028) (lf 12684861595) (lf 12684861595)) (node (lf 47834058006599) (lf 103365233573926) (lf 47834058006599) (lf 47834058006599)) (lf 9150634525732254580904) (lf 3408225)) (node (node (lf 127005875314855) (lf 9150666019036560490540) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787917) (lf 15570108504) (lf 6241787917) (lf 6241787917)) (lf 16846315731) (lf 107212853116956))) (node (node (node (lf 2885787659) (lf 981902379597906006) (lf 2885787659) (lf 2885787659)) (node (lf 93694038668630720082395158) (lf 9150485886046581620800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 1099005860212703312) (lf 5973385289) (lf 5973385289)) (lf 2056439)) (node (node (lf 1728659) (lf 927820696397660176) (lf 1728659) (lf 1728659)) (node (lf 33538661785629) (lf 15838576648) (lf 33538661785629) (lf 33538661785629)) (lf 16443580645) (lf 3424565)) (node (node (lf 221207) (lf 900812289283096616) (lf 221207) (lf 221207)) (node (lf 44535120453701) (lf 120957688315946) (lf 44535120453701) (lf 44535120453701)) (lf 8389500973) (lf 3441009)) (node (node (lf 15637749927) (lf 8855392014166615818286) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 8117414170323392626744) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004498644) (lf 900827139132686376))) (node (node (node (lf 24740957921293) (lf 9150287701274697891856) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136309) (lf 8855392028460266979400) (lf 66524279136309) (lf 66524279136309)) (lf 8389369947) (lf 8657969217)) (node (node (lf 1761431) (lf 7084324429206577840156) (lf 1761431) (lf 1761431)) (node (lf 516143) (lf 8560036924712169029644) (lf 516143) (lf 516143)) (lf 15638257863) (lf 3473729)) (node (node (lf 8191210140627507527822) (lf 9150512894450206359592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745161) (lf 107764756545596) (lf 57730333745161) (lf 57730333745161)) (lf 16175194343) (lf 3187075)) (node (node (lf 1053937981860438154) (lf 900825483422728244) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 663569) (lf 909830484191166524) (lf 663569) (lf 663569)) (lf 16577781975) (lf 107215269134388)))) (node (node (node (node (lf 548869) (lf 1080971125435793466) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 7822284278442500816950) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 945863679390908484) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675)) (node (node (lf 9731956871) (lf 819734300642934800) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 12819185706) (lf 33539064487979) (lf 33539064487979)) (lf 1827031) (lf 3375389)) (node (node (lf 12550627467) (lf 7084387479601361141788) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 8707745985290935238668) (lf 1614019) (lf 1614019)) (lf 136904835915945) (lf 3457359)) (node (node (lf 1867944) (lf 837764097012875308) (lf 1867944) (lf 1867944)) (node (lf 7315529803) (lf 120959835799626) (lf 7315529803) (lf 7315529803)) (lf 140753663541480) (lf 878301992559493136))) (node (node (node (lf 11208351879) (lf 1117002671837872200) (lf 11208351879) (lf 11208351879)) (node (lf 102266796662930) (lf 8855337977568157040698) (lf 102266796662930) (lf 102266796662930)) (node (lf 48934106587207) (lf 108857557385286) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792886373586534460)) (node (node (lf 87970662170764) (lf 837748703850086416) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311931) (lf 747674506507681800) (lf 68723839311931) (lf 68723839311931)) (lf 1990887) (lf 3162411)) (node (node (lf 12684894365) (lf 963856090486456348) (lf 12684894365) (lf 12684894365)) (node (lf 118211393167559) (lf 129753513033766) (lf 118211393167559) (lf 118211393167559)) (lf 7181262891) (lf 3514795)) (node (node (lf 1035927981531660455) (lf 864786790262145070) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7315431437) (lf 129757942218856) (lf 7315431437) (lf 7315431437)) (lf 2007157) (lf 878307490923020316))) (node (node (node (lf 10403029131) (lf 119859854671962) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957927) (lf 8855392024062220468288) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9003002015344788996178) (lf 1794139) (lf 1794139)) (lf 2023615)) (node (node (lf 1286291) (lf 954842294161932304) (lf 1286291) (lf 1286291)) (node (lf 106115557187757) (lf 107757508788232) (lf 106115557187757) (lf 106115557187757)) (lf 15906676933) (lf 3522871)) (node (node (lf 1319067) (lf 92367298658344) (lf 1319067) (lf 1319067)) (node (lf 57729796874311) (lf 103366038880306) (lf 57729796874311) (lf 57729796874311)) (lf 1080994218402152620) (lf 3539313)) (node (node (lf 1400875) (lf 1080959576402952238) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 8707746009480191049784) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 136355885383892) (lf 107213926858796))) (node (node (node (lf 86321394720907) (lf 8855193839290336739344) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524816023605) (lf 9150666034429723279432) (lf 66524816023605) (lf 66524816023605)) (lf 68725718605853) (lf 17248952513)) (node (node (lf 14429642887) (lf 8855211860285916020764) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 107761535320076) (lf 1564847) (lf 1564847)) (lf 16577781959) (lf 3178821)) (node (node (lf 4362346513) (lf 954855488301465640) (lf 4362346513) (lf 4362346513)) (node (lf 127556839325892) (lf 12617187388) (lf 127556839325892) (lf 127556839325892)) (lf 16040943791) (lf 3391869)) (node (node (lf 33538124898317) (lf 105561438289972) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965201) (lf 103359999246396) (lf 7583965201) (lf 7583965201)) (lf 66528306077785) (lf 117660831105076)))) (node (node (node (node (lf 1204359) (lf 927848738507571264) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260774) (lf 8855337975369133785142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672078421) (lf 1062957271447371844) (lf 64327672078421) (lf 64327672078421)) (lf 16846315707)) (node (node (lf 13892706443) (lf 1080943082922737680) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 13557555274) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1585337443753328672) (lf 3522845)) (node (node (lf 51129237069837) (lf 837755300919853084) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 8707773006888699510796) (lf 1613893) (lf 1613893)) (lf 128108474212521) (lf 3424599)) (node (node (lf 30239321546759) (lf 864785694777147436) (lf 30239321546759) (lf 30239321546759)) (node (lf 5033730061) (lf 720976) (lf 5033730061) (lf 5033730061)) (lf 7852679219) (lf 927848735286345744))) (node (node (node (lf 13356032135) (lf 1080977173353726030) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286643) (lf 963872583160873018) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 111056580640842) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007727)) (node (node (lf 10738606222) (lf 9150449830861283524624) (lf 10738606222) (lf 10738606222)) (node (lf 68723570860077) (lf 1062940778772611080) (lf 68723570860077) (lf 68723570860077)) (lf 1990851) (lf 3309867)) (node (node (lf 14832345229) (lf 1116978477817331740) (lf 14832345229) (lf 14832345229)) (node (lf 127007083520135) (lf 8117396146029278461990) (lf 127007083520135) (lf 127007083520135)) (lf 15906726059) (lf 3309923)) (node (node (lf 1384489) (lf 7822239238048180518958) (lf 1384489) (lf 1384489)) (node (lf 12249124497688330010636) (lf 846774591849726002) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 68727597867061) (lf 963877533110681628))) (node (node (node (lf 13624270987) (lf 6198808649475800924176) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 963875881695756352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 1099008059235991640) (lf 138003542139083) (lf 138003542139083)) (lf 8658067577)) (node (node (lf 14228357266) (lf 9150666003643397701648) (lf 14228357266) (lf 14228357266)) (node (lf 105565801365676) (lf 108857557303304) (lf 105565801365676) (lf 105565801365676)) (lf 1876165) (lf 3359035)) (node (node (lf 1826977) (lf 7379562412976084877352) (lf 1826977) (lf 1826977)) (node (lf 48933703852101) (lf 103366441533496) (lf 48933703852101) (lf 48933703852101)) (lf 1957999) (lf 3309941)) (node (node (lf 90068884532266470469812234) (lf 954863182198259764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 8707854095871248138296) (lf 5436465169) (lf 5436465169)) (lf 7986896951) (lf 94566322036780))) (node (node (node (lf 774704907479523466) (lf 6715389541134645952528) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106115288719529) (lf 9150548947436481200212) (lf 106115288719529) (lf 106115288719529)) (lf 1024093) (lf 3219847)) (node (node (lf 12349341846) (lf 7822203199355556839452) (lf 12349341846) (lf 12349341846)) (node (lf 96718788228421268288241696) (lf 120955675049996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1908841) (lf 3342661)) (node (node (lf 10805813393) (lf 1116985074887098408) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 134153036005436) (lf 6107553867) (lf 6107553867)) (lf 8855513644349823500462) (lf 3506557)) (node (node (lf 1351139265865949196) (lf 1080977167783411764) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 63228026183699) (lf 1044938474623008828) (lf 63228026183699) (lf 63228026183699)) (lf 113643749955258445950943320) (lf 878304194132918326)))) (node (node (node (node (lf 1597587) (lf 1080971125838446656) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 8855401025763917086774) (lf 32439284441139) (lf 32439284441139)) (node (lf 14295916741) (lf 9002956971651933814852) (lf 14295916741) (lf 14295916741)) (lf 1130536563082215610)) (node (node (lf 1187857) (lf 7084369458605781860368) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 14765514844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 942181) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 8043645193033766928412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561655931074) (lf 8117513225325939146764) (lf 116561655931074) (lf 116561655931074)) (lf 136904835670185) (lf 3391835)) (node (node (lf 100617059377319) (lf 9150539918246993887276) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241787973) (lf 16375513168) (lf 6241787973) (lf 6241787973)) (lf 16443662547) (lf 1116999919636250640))) (node (node (node (lf 40133315338245) (lf 981901280086278228) (lf 40133315338245) (lf 40133315338245)) (node (lf 1387141674337476658) (lf 1116994970491748410) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 9076798001593970114710) (lf 9003074068540780544074) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 5570453523) (lf 9150485859658302554128) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311925) (lf 655368) (lf 68723839311925) (lf 68723839311925)) (lf 7047258181) (lf 3506479)) (node (node (lf 270363) (lf 9150368779262130241576) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 103365502009386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727060930667) (lf 3309929)) (node (node (lf 57728185999369) (lf 864786794288775214) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 7453331383668640809016) (lf 61028197556295) (lf 61028197556295)) (lf 68727329169461) (lf 107212853706780))) (node (node (node (lf 7453250302387237781643) (lf 6715317483540607893520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 1080969472007602240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9224371956933029609626) (lf 8658034801)) (node (node (lf 5838921751) (lf 7084306414808068325404) (lf 5838921751) (lf 5838921751)) (node (lf 105565801250972) (lf 127550328799240) (lf 105565801250972) (lf 105565801250972)) (lf 7986798663) (lf 3350935)) (node (node (lf 1237135) (lf 8855337967672552390696) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 12348751928) (lf 48933166948361) (lf 48933166948361)) (lf 7584210991) (lf 3424633)) (node (node (lf 102815948431499) (lf 900822184887795764) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 7748515319844572790844) (lf 5436465169) (lf 5436465169)) (lf 16712130775) (lf 954858784151683107))) (node (node (node (lf 94568470151309) (lf 8855211853688846254096) (lf 94568470151309) (lf 94568470151309)) (node (lf 136901614297257) (lf 9150666042126304673878) (lf 136901614297257) (lf 136901614297257)) (lf 68725718556701) (lf 3350935)) (node (node (lf 6107127827) (lf 864776894657495068) (lf 6107127827) (lf 6107127827)) (node (lf 1153027620231151800) (lf 8117396131735627300876) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129453998121) (lf 3293515)) (node (node (lf 12953329809) (lf 864785690750517292) (lf 12953329809) (lf 12953329809)) (node (lf 120410416439435) (lf 120959433146436) (lf 120410416439435) (lf 120410416439435)) (lf 13577380161132323242064) (lf 3506559)) (node (node (lf 103915460059277) (lf 116556554731572) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092925651) (lf 9003056046445689634876) (lf 133605092925651) (lf 133605092925651)) (lf 136905641238713) (lf 1080971125167358006))))) (node (node (node (node (node (lf 90117) (lf 954870335869190202) (lf 90117) (lf 90117)) (node (lf 15906218125) (lf 136347764326452) (lf 15906218125) (lf 15906218125)) (node (lf 51133264076883) (lf 909834882237677636) (lf 51133264076883) (lf 51133264076883)) (lf 1153058410180968632)) (node (node (lf 5301739535) (lf 8855220860888101011472) (lf 5301739535) (lf 5301739535)) (node (lf 16711622825) (lf 122604942393356) (lf 16711622825) (lf 16711622825)) (lf 14832844956) (lf 3457297)) (node (node (lf 14698127515) (lf 85770228891676) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 7453367388276404027404) (lf 581699) (lf 581699)) (lf 136905372803303) (lf 3490125)) (node (node (lf 1409192) (lf 94566321913900) (lf 1409192) (lf 1409192)) (node (lf 1053962173196812426) (lf 13288276038) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1153054011731837160) (lf 878294295977984016))) (node (node (node (lf 2617319431) (lf 963880284506996808) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 8043645209526441345082) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443416773) (lf 9003002007648207601732) (lf 16443416773) (lf 16443416773)) (lf 114852675792889672658419804)) (node (node (lf 10035389081661512728588) (lf 7896044212248988041232) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35738222026805) (lf 990896933999181884) (lf 35738222026805) (lf 35738222026805)) (lf 1990885) (lf 3424553)) (node (node (lf 14832345243) (lf 900805695703154716) (lf 14832345243) (lf 14832345243)) (node (lf 43435608825863) (lf 107763280150566) (lf 43435608825863) (lf 43435608825863)) (lf 1925227) (lf 3440993)) (node (node (lf 100617059360903) (lf 1080958476891324460) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529741) (lf 16375513176) (lf 7315529741) (lf 7315529741)) (lf 16846315699) (lf 878301993364799516))) (node (node (node (lf 5033271307) (lf 1117010368419266646) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855654) (lf 900825486912454720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 990907372917162066) (lf 8120901717) (lf 8120901717)) (lf 2056431)) (node (node (lf 12013723795) (lf 7896161305839299887120) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 891816085010481160) (lf 68723570810925) (lf 68723570810925)) (lf 15638241477) (lf 3359031)) (node (node (lf 221199) (lf 954855485616848936) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 129753781469226) (lf 48933166964805) (lf 48933166964805)) (lf 132507057873069) (lf 3457393)) (node (node (lf 128105521160359) (lf 9150539919346505515054) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998051014) (lf 8560136028093227171896) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136355885498596) (lf 92367298560035))) (node (node (node (lf 1946296333) (lf 702640715028725776) (lf 1946296333) (lf 1946296333)) (node (lf 66524816023607) (lf 9150539933640156676168) (lf 66524816023607) (lf 66524816023607)) (lf 6241869853) (lf 1056833)) (node (node (lf 12282159251) (lf 7822194192156302082076) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 93467883945996) (lf 1581247) (lf 1581247)) (lf 15638257831) (lf 3506497)) (node (node (lf 2214830097) (lf 7896161319033439420456) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 111063291478076) (lf 128106595147973) (lf 128106595147973)) (lf 16175194319) (lf 3219847)) (node (node (lf 1053944578930204810) (lf 954868679756480564) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7583965201) (lf 7748542341442337062972) (lf 7583965201) (lf 7583965201)) (lf 16577781943) (lf 109964249595956)))) (node (node (node (node (lf 155659) (lf 1116999922454822970) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 8855301946572114755638) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 107758045757508) (lf 64327672045651) (lf 64327672045651)) (lf 8255135803)) (node (node (lf 11745239183) (lf 864770297587728400) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 12819251250) (lf 32439015923739) (lf 32439015923739)) (lf 1827023) (lf 3391773)) (node (node (lf 14698111115) (lf 7379535384781250838556) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 8117459182130410602508) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 3490127)) (node (node (lf 1867948) (lf 7379562415175108132908) (lf 1867948) (lf 1867948)) (node (lf 5436432397) (lf 129755928952906) (lf 5436432397) (lf 5436432397)) (lf 140753663525096) (lf 878304191582781456))) (node (node (node (lf 13355835527) (lf 109964250021960) (lf 13355835527) (lf 13355835527)) (node (lf 133053390700723) (lf 900822188377571386) (lf 133053390700723) (lf 133053390700723)) (node (lf 65426781003847) (lf 990900775847329862) (lf 65426781003847) (lf 65426781003847)) (lf 1056891)) (node (node (lf 87970662170764) (lf 7379562399781945344016) (lf 87970662170764) (lf 87970662170764)) (node (lf 33539064504365) (lf 9395339272) (lf 33539064504365) (lf 33539064504365)) (lf 1892547) (lf 3195179)) (node (node (lf 14832378013) (lf 981870488995971100) (lf 14832378013) (lf 14832378013)) (node (lf 113812943986823) (lf 134151559610406) (lf 113812943986823) (lf 113812943986823)) (lf 16040960235) (lf 3539297)) (node (node (lf 1035923583082487942) (lf 954858784151732270) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7315628045) (lf 134155988795496) (lf 7315628045) (lf 7315628045)) (lf 66528306159669) (lf 900827138327379996))) (node (node (node (lf 11476770955) (lf 1117024662070427760) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 9150539929242110165056) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 9003074072938827055186) (lf 67626206978123) (lf 67626206978123)) (lf 1958079)) (node (node (lf 1745043) (lf 9150548910053085855760) (lf 1745043) (lf 1745043)) (node (lf 106115557187741) (lf 107758045659144) (lf 106115557187741) (lf 106115557187741)) (lf 1941733) (lf 3178809)) (node (node (lf 1319063) (lf 7084369471799921393704) (lf 1319063) (lf 1319063)) (node (lf 44535120453641) (lf 11946033202) (lf 44535120453641) (lf 44535120453641)) (lf 131957302050988) (lf 3178869)) (node (node (lf 32438747504683) (lf 1116988373421981742) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 101160975990840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543) (lf 878307491996762156))) (node (node (node (lf 95117487743115) (lf 9150341744470226436112) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524279119913) (lf 1117002667073142856) (lf 66524279119913) (lf 66524279119913)) (lf 761941) (lf 141303889133760)) (node (node (lf 14429905047) (lf 9150359765465805717532) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 111060070252556) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 3195205)) (node (node (lf 270353) (lf 9150548923247225389096) (lf 270353) (lf 270353)) (node (lf 15570903238) (lf 120958896275516) (lf 15570903238) (lf 15570903238)) (lf 16040911055) (lf 3416479)) (node (node (lf 59927477723179) (lf 954873077803057204) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026200147) (lf 990895278289190972) (lf 63228026200147) (lf 63228026200147)) (lf 66528306077753) (lf 131954482479156)))) (node (node (node (node (lf 1597575) (lf 954870336271843392) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 9150485880549023481910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 945863679793578052) (lf 64327403610181) (lf 64327403610181)) (lf 16846250203)) (node (node (lf 11745222791) (lf 1116971880478572560) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 14966931530) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1585337443753263136) (lf 3359007)) (node (node (lf 10478020867438799962124) (lf 7379562406379015110684) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5704851525) (lf 945832893065330700) (lf 5704851525) (lf 5704851525)) (lf 136905372803273) (lf 3178841)) (node (node (lf 56628540153895) (lf 900814491796176940) (lf 56628540153895) (lf 56628540153895)) (node (lf 7315628107) (lf 14764703824) (lf 7315628107) (lf 7315628107)) (lf 7718199347) (lf 963877532305375248))) (node (node (node (lf 891803995751956615) (lf 1117005970372755534) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64325255864371) (lf 9150566947541339553850) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 990902974870585418) (lf 999917328870719638) (lf 999917328870719638)) (lf 974959)) (node (node (lf 10738606220) (lf 864770301614358544) (lf 10738606220) (lf 10738606220)) (node (lf 68723570860061) (lf 12348489736) (lf 68723570860061) (lf 68723570860061)) (lf 1089999768121016514) (lf 3326251)) (node (node (lf 14832607389) (lf 8855211866882985787432) (lf 14832607389) (lf 14832607389)) (node (lf 127008023109831) (lf 846767994779959334) (lf 127008023109831) (lf 127008023109831)) (lf 16846250187) (lf 3342691)) (node (node (lf 31338833174537) (lf 7822257252446690033710) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285802479628) (lf 1098976173398556722) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 66528306044981) (lf 981891931620196380))) (node (node (node (lf 11476885643) (lf 6346382602065745772560) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 8855419045659984740416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 9003074078436385194076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067569)) (node (node (lf 1237015) (lf 1080943083728535568) (lf 1237015) (lf 1237015)) (node (lf 105565801365660) (lf 1044943972181000200) (lf 105565801365660) (lf 105565801365660)) (lf 7047274567) (lf 3440955)) (node (node (lf 1269911) (lf 9150449844055423057960) (lf 1269911) (lf 1269911)) (node (lf 57729796874309) (lf 107764488110136) (lf 57729796874309) (lf 57729796874309)) (lf 7584211051) (lf 3342709)) (node (node (lf 102816082665643) (lf 1080963973643681844) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465225) (lf 7305793462074738245692) (lf 5436465225) (lf 5436465225)) (lf 7986667575) (lf 107213927448620))) (node (node (node (lf 85771571798154) (lf 6862963493724590800912) (lf 85771571798154) (lf 85771571798154)) (node (lf 12953526455) (lf 8855419056655101018196) (lf 12953526455) (lf 12953526455)) (lf 761885) (lf 3293443)) (node (node (lf 1269787) (lf 8855220867485170778140) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 127552744914956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 62129454227497) (lf 3162439)) (node (node (lf 12953329821) (lf 7822203208151649861676) (lf 12953329821) (lf 12953329821)) (node (lf 7181295691) (lf 111063828348996) (lf 7181295691) (lf 7181295691)) (lf 1974385) (lf 3539325)) (node (node (lf 12684992683) (lf 1117005965339246644) (lf 12684992683) (lf 12684992683)) (node (lf 102158438002440724053245970) (lf 1098981670956761148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 113643749955258445950943288) (lf 900827140072210486)))) (node (node (node (node (lf 106662426919046) (lf 1116999922857476160) (lf 106662426919046) (lf 106662426919046)) (node (lf 30240126951443) (lf 9150666024534118629430) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443416787) (lf 990899676335767620) (lf 16443416787) (lf 16443416787)) (lf 68727329366109)) (node (node (lf 44531361898505) (lf 7896026197850478526480) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150620029082) (lf 14967079004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 942183) (lf 3211559)) (node (node (lf 10478164998020038606860) (lf 8855301932278463594524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125357748953282) (lf 8707854071681992327180) (lf 125357748953282) (lf 125357748953282)) (lf 9150666052579048063176) (lf 3490139)) (node (node (lf 96218610196615) (lf 954857687324721196) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315529797) (lf 14093582418) (lf 7315529797) (lf 7315529797)) (lf 16443662515) (lf 107212048400400))) (node (node (node (lf 40134926016521) (lf 1080980471888609364) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136882) (lf 7600959383852160712768) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973401685) (lf 127550328864848) (lf 5973401685) (lf 5973401685)) (lf 2105583)) (node (node (lf 1237139) (lf 900799098633388048) (lf 1237139) (lf 1237139)) (node (lf 35738221912093) (lf 720904) (lf 35738221912093) (lf 35738221912093)) (lf 7852630117) (lf 3522863)) (node (node (lf 270359) (lf 783718702461075496) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 111062083518506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389533805) (lf 3285391)) (node (node (lf 1333122668064743462) (lf 7822320302841473335342) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12322785372643846045710) (lf 846777890384609336) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 112434676557187077582389332) (lf 107213658423336))) (node (node (node (lf 1155085) (lf 6862891436130552741904) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 1116998269026631744) (lf 1515577) (lf 1515577)) (lf 9224371956382669815962) (lf 1056889)) (node (node (lf 1237139) (lf 8855193845887406506012) (lf 1237139) (lf 1237139)) (node (lf 532543) (lf 1062977062656868360) (lf 532543) (lf 532543)) (lf 6912794663) (lf 3375425)) (node (node (lf 1564823) (lf 9150485872852442087464) (lf 1564823) (lf 1564823)) (node (lf 57729259970569) (lf 127555697705016) (lf 57729259970569) (lf 57729259970569)) (lf 7449960527) (lf 3449251)) (node (node (lf 129205167038635) (lf 954865381221548084) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434513) (lf 8117450201319434911804) (lf 62127843434513) (lf 62127843434513)) (lf 16712130743) (lf 954858784151855150))) (node (node (node (lf 1171471) (lf 9150359758868735950864) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 1080981566635507798) (lf 16711622839) (lf 16711622839)) (lf 8389369885) (lf 3178761)) (node (node (lf 6107389979) (lf 900805692213329948) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 8560117989505461846028) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 66527500509225) (lf 3342667)) (node (node (lf 319523) (lf 900814488306352172) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 127556503011396) (lf 129206509461643) (lf 129206509461643)) (lf 13577380161132323209296) (lf 3539327)) (node (node (lf 130304812884139) (lf 1117010363385823284) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410819158163) (lf 891820483728162884) (lf 120410819158163) (lf 120410819158163)) (lf 1153058410315284712) (lf 1116999922186387510))))) (node (node (node (node (node (lf 155653) (lf 963877535123947578) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 8855274924974350483510) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972369477) (lf 8117477227315245695044) (lf 48933972369477) (lf 48933972369477)) (lf 2056315)) (node (node (lf 5301985295) (lf 9150368766067990708240) (lf 5301985295) (lf 5301985295)) (node (lf 1116998273120780456) (lf 1062972117002059788) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14832795804) (lf 3490065)) (node (node (lf 12550627475) (lf 7084369465202851627036) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 882782498147827724) (lf 614467) (lf 614467)) (lf 132506789404873) (lf 3359055)) (node (node (lf 15302230184) (lf 7084387488397454164012) (lf 15302230184) (lf 15302230184)) (node (lf 5436432453) (lf 13556645962) (lf 5436432453) (lf 5436432453)) (lf 132507124990184) (lf 878296495001272336))) (node (node (node (lf 4764803079) (lf 981894683016511560) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 864793391358541882) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364932) (lf 9003074065242245660740) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672658288700)) (node (node (lf 10035389081661512728584) (lf 8855274904083629555728) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222026797) (lf 120959097602128) (lf 35738222026797) (lf 35738222026797)) (lf 1876163) (lf 3506473)) (node (node (lf 121506572230797) (lf 8855392004271011168284) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 11140726822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742763) (lf 3473761)) (node (node (lf 127005875364007) (lf 1116987273910353964) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628101) (lf 129757136912476) (lf 7315628101) (lf 7315628101)) (lf 16309182643) (lf 878304192388087836))) (node (node (node (lf 5033517067) (lf 117660831416406) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 8855365002464456196160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 1062964968028831826) (lf 8120901705) (lf 8120901705)) (lf 2056383)) (node (node (lf 12013756563) (lf 8855391997673941401616) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810909) (lf 103359462211592) (lf 68723570810909) (lf 68723570810909)) (lf 1908965) (lf 3424567)) (node (node (lf 188431) (lf 1080956277062271016) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 134151828045866) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823917) (lf 3482023)) (node (node (lf 15637881001) (lf 954858786836348974) (lf 15637881001) (lf 15637881001)) (node (lf 999912930287337614) (lf 9002857885863061717048) (lf 999912930287337614) (lf 999912930287337614)) (lf 136355885498580) (lf 92367298781224))) (node (node (node (lf 3020038157) (lf 7084306408210998558736) (lf 3020038157) (lf 3020038157)) (node (lf 66524279136297) (lf 954873080487510088) (lf 66524279136297) (lf 66524279136297)) (lf 6241869909) (lf 17249018097)) (node (node (lf 14429642899) (lf 7895981168451274506268) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 101164465455116) (lf 1564859) (lf 1564859)) (lf 16040911047) (lf 3522881)) (node (node (lf 4362346525) (lf 8855392010868080934952) (lf 4362346525) (lf 4362346525)) (node (lf 127556839325892) (lf 12617121852) (lf 127556839325892) (lf 127556839325892)) (lf 16175194287) (lf 3309947)) (node (node (lf 1053944579064422538) (lf 1080969471201902644) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583965257) (lf 8117477222917199183932) (lf 7583965257) (lf 7583965257)) (lf 16577650871) (lf 113262784528436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866972730) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 9150449851752004452406) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 990899676335702084) (lf 64327135158341) (lf 64327135158341)) (lf 114248065300118170422165562)) (node (node (lf 13892722831) (lf 900799095143563280) (lf 13892722831) (lf 13892722831)) (node (lf 67623924883483) (lf 12819333180) (lf 67623924883483) (lf 67623924883483)) (lf 1585337443753328720) (lf 3440925)) (node (node (lf 14698373275) (lf 8855274910680699322396) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 909804095912099852) (lf 1663171) (lf 1663171)) (lf 132506789388489) (lf 3162451)) (node (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 6241738821) (lf 134153975529546) (lf 6241738821) (lf 6241738821)) (lf 7986913395) (lf 878307490117713936))) (node (node (node (lf 11208417415) (lf 954876383787122766) (lf 11208417415) (lf 11208417415)) (node (lf 133053122240658) (lf 8855392020763685584954) (lf 133053122240658) (lf 133053122240658)) (node (lf 12618104419557713690646) (lf 1044943972181082182) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1056879)) (node (node (lf 9731948684) (lf 7600923328666862616592) (lf 9731948684) (lf 9731948684)) (node (lf 33539064504349) (lf 828739301008310280) (lf 33539064504349) (lf 33539064504349)) (lf 1990891) (lf 3244331)) (node (node (lf 121506840682637) (lf 9150666010240467468316) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 7231952430489609371686) (lf 127008023060679) (lf 127008023060679)) (lf 16846266603) (lf 3162467)) (node (node (lf 1035927981128999046) (lf 1116988373152989230) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249124504285802479684) (lf 6936804531906789441586) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 68727329415253) (lf 927848736091652124))) (node (node (node (lf 13624254603) (lf 131954482577520) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 954868682440998976) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374922) (lf 1062970465587003480) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 9445859000902036996286)) (node (node (lf 14295474323) (lf 963849493416689680) (lf 14295474323) (lf 14295474323)) (node (lf 103916399599773) (lf 1044942872669356040) (lf 103916399599773) (lf 103916399599773)) (lf 16443547845) (lf 3309881)) (node (node (lf 1319055) (lf 9150404808059149271080) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 11946098738) (lf 48933166964745) (lf 48933166964745)) (lf 130307833233580) (lf 3195253)) (node (node (lf 32438747488267) (lf 864791188308672564) (lf 32438747488267) (lf 32438747488267)) (node (lf 663631) (lf 1044936275599687736) (lf 663631) (lf 663631)) (lf 8121147479) (lf 927848737165393964))) (node (node (node (lf 95118293049483) (lf 756683910557270032) (lf 95118293049483) (lf 95118293049483)) (node (lf 66524816023593) (lf 9150666037728258162766) (lf 66524816023593) (lf 66524816023593)) (lf 8389369941) (lf 3162371)) (node (node (lf 1515671) (lf 774704906136551452) (lf 1515671) (lf 1515671)) (node (lf 11806208975238779568160) (lf 9395896332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15503777959) (lf 3260741)) (node (node (lf 532513) (lf 9150666016837537234984) (lf 532513) (lf 532513)) (node (lf 15570903236) (lf 127555966140476) (lf 15570903236) (lf 15570903236)) (lf 16040911023) (lf 3441021)) (node (node (lf 59926403964941) (lf 1117002666804314164) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033483997203) (lf 1044938474622943292) (lf 50033483997203) (lf 50033483997203)) (lf 66528305946681) (lf 136352529055796)))) (node (node (node (node (lf 1204363) (lf 963877535526600768) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 8855392018564662329398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 8117513256112264724548) (lf 64327672045637) (lf 64327672045637)) (lf 16846250171)) (node (node (lf 13892706439) (lf 79173159125008) (lf 13892706439) (lf 13892706439)) (node (lf 103916399583387) (lf 1564752) (lf 103916399583387) (lf 103916399583387)) (lf 1585337443484827680) (lf 3490079)) (node (node (lf 10478164982626875817996) (lf 7600923335263932383260) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681115941660810297348) (lf 76971720179724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803241) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 7896161321232462676012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 15570108496) (lf 6241738765) (lf 6241738765)) (lf 16577896691) (lf 981891930814890000))) (node (node (node (lf 22541129293831) (lf 113262784905294) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325524299827) (lf 9150666026733141884986) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 1062960569982255178) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093889000144529899582)) (node (node (lf 5570224147) (lf 7600959357463881646096) (lf 5570224147) (lf 5570224147)) (node (lf 35738221977645) (lf 12616957960) (lf 35738221977645) (lf 35738221977645)) (lf 7315726437) (lf 3506477)) (node (node (lf 121508719730829) (lf 774711503206318120) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 9002857875967457067046) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15772246187) (lf 3178857)) (node (node (lf 57728185999399) (lf 837765196524503086) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285802430476) (lf 7231970454783723536440) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 66528305913909) (lf 1080971123422527516))) (node (node (node (lf 13624369291) (lf 6420169578360718196752) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 981890280205271104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8191345281055680184474) (lf 1056893)) (node (node (lf 3691175955) (lf 1116971880747565072) (lf 3691175955) (lf 3691175955)) (node (lf 864795044787617948) (lf 1062960569982205960) (lf 864795044787617948) (lf 864795044787617948)) (lf 7047274535) (lf 3506491)) (node (node (lf 1269903) (lf 864783495753891880) (lf 1269903) (lf 1269903)) (node (lf 44535120437257) (lf 111063023042616) (lf 44535120437257) (lf 44535120437257)) (lf 7584211047) (lf 3252619)) (node (node (lf 96218878664843) (lf 1116992771199516724) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434569) (lf 7453367414664683094076) (lf 62127843434569) (lf 62127843434569)) (lf 16712130803) (lf 878307492130979886))) (node (node (node (lf 94567664820362) (lf 7822194185559232315408) (lf 94567664820362) (lf 94567664820362)) (node (lf 136902151184567) (lf 9150666041026793046100) (lf 136902151184567) (lf 136902151184567)) (lf 8389369885) (lf 3318163)) (node (node (lf 3959660571) (lf 783712105391308828) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 129751768203276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 66528037642313) (lf 3293511)) (node (node (lf 1319057) (lf 783720901484331052) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 13153992772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129722695761) (lf 3359103)) (node (node (lf 11611234445) (lf 1080980466318344244) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222074355730) (lf 8707854098070271393852) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 113643749955258445950812216) (lf 954870335600754742)))) (node (node (node (node (lf 872488965) (lf 107215269625920) (lf 872488965) (lf 872488965)) (node (lf 63225878470707) (lf 1080963974449463350) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206597) (lf 1062957271447437380) (lf 134705007206597) (lf 134705007206597)) (lf 68727329366077)) (node (node (lf 44531361882121) (lf 8855256889685120040976) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 15839256684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 106994141370981130044981282) (lf 3227943)) (node (node (lf 10478164998020239958028) (lf 9150449837458353291292) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125358554259650) (lf 9003074034455920082956) (lf 125358554259650) (lf 125358554259650)) (lf 9150666052579048063144) (lf 3318163)) (node (node (lf 127005338443943) (lf 9150548925446248644652) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436383245) (lf 134154512400466) (lf 5436383245) (lf 5436383245)) (lf 16577880275) (lf 878294296783290396))) (node (node (node (lf 9740205152082650513412) (lf 1117009268907638868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 8043681241621995257920) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 134148203937872) (lf 5973401673) (lf 5973401673)) (lf 2105567)) (node (node (lf 1269907) (lf 8855364976076177129488) (lf 1269907) (lf 1269907)) (node (lf 68723839311917) (lf 14764703752) (lf 68723839311917) (lf 68723839311917)) (lf 7852564549) (lf 3162419)) (node (node (lf 270351) (lf 819747494782468136) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 11409162282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727060930605) (lf 3375473)) (node (node (lf 1333122668064743432) (lf 7822347324439237607470) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12322920481182758551566) (lf 7748479288848530505784) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 112434528969722038816768052) (lf 878304193193394216))) (node (node (node (lf 1140957195) (lf 7084252365015470014480) (lf 1140957195) (lf 1140957195)) (node (lf 35737953558581) (lf 8855365006862502707272) (lf 35737953558581) (lf 35737953558581)) (lf 1810525) (lf 8658034753)) (node (node (lf 1237127) (lf 756690507627036700) (lf 1237127) (lf 1237127)) (node (lf 516155) (lf 91268860657676) (lf 516155) (lf 516155)) (lf 16040927463) (lf 3408193)) (node (node (lf 1564815) (lf 900812292772921384) (lf 1564815) (lf 1564815)) (node (lf 48933703852041) (lf 129754720993336) (lf 48933703852041) (lf 48933703852041)) (lf 7449927759) (lf 3506553)) (node (node (lf 102816082649227) (lf 1116994970222805044) (lf 102816082649227) (lf 102816082649227)) (node (lf 663625) (lf 7453376421863937851452) (lf 663625) (lf 663625)) (lf 16577880279) (lf 107214597963828))) (node (node (node (lf 1140973579) (lf 774698309066784784) (lf 1140973579) (lf 1140973579)) (node (lf 12953526441) (lf 1117012562677792858) (lf 12953526441) (lf 12953526441)) (lf 121510733455517) (lf 3211529)) (node (node (lf 10537361555) (lf 954848888547082268) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 8707691942095406694412) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 108807751456828358694338600) (lf 3375437)) (node (node (lf 352291) (lf 954857684640104492) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 129755526299716) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13577380161132188991568) (lf 107215269134371)) (node (node (lf 130303739125901) (lf 1117012562409111604) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929188018558074372242) (lf 891820484265033796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153058410315284664) (lf 107214598537270))))) (node (node (node (node (node (lf 286725) (lf 981891933633462330) (lf 286725) (lf 286725)) (node (lf 1062952877763674252) (lf 7379562420672666271798) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610195) (lf 8707773037675025088580) (lf 64327403610195) (lf 64327403610195)) (lf 8389615707)) (node (node (lf 9731956875) (lf 783705508321542160) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 12819152934) (lf 1531963) (lf 1531963)) (lf 1827035) (lf 3522833)) (node (node (lf 14698111123) (lf 8855256896282189807644) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 8117450174931155845132) (lf 680003) (lf 680003)) (lf 136904835915977) (lf 3408207)) (node (node (lf 15302230184) (lf 7822257251347178405932) (lf 15302230184) (lf 15302230184)) (node (lf 6241787979) (lf 13556711498) (lf 6241787979) (lf 6241787979)) (lf 140753663541484) (lf 107212047810576))) (node (node (node (lf 4765048839) (lf 1080973874818842696) (lf 4765048839) (lf 4765048839)) (node (lf 133602945163411) (lf 7822320309438543102010) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 8707773038774536716358) (lf 1761367) (lf 1761367)) (lf 114852675792889672121417788)) (node (node (lf 10035389081661512712200) (lf 9150422809263519252496) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35738222026781) (lf 129757338239056) (lf 35738222026781) (lf 35738222026781)) (lf 1925351) (lf 3522857)) (node (node (lf 10805813389) (lf 954848891231698972) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821732469624815622) (lf 11140792358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8255266891) (lf 3490145)) (node (node (lf 819750800968704134) (lf 819750793317351470) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6241689613) (lf 134155183489116) (lf 6241689613) (lf 6241689613)) (lf 9224480056519836713138) (lf 864776894657355804))) (node (node (node (lf 9597722763) (lf 1080983770423492698) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 927847084676726848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495457864) (lf 1098993765584666706) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2023663)) (node (node (lf 14161436819) (lf 9150539902853831098384) (lf 14161436819) (lf 14161436819)) (node (lf 68723570745373) (lf 891820483057057800) (lf 68723570745373) (lf 68723570745373)) (lf 16443613413) (lf 3506487)) (node (node (lf 10551816850932691550222) (lf 1116985074618105896) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 40136939708425) (lf 101167015591986) (lf 40136939708425) (lf 40136939708425)) (lf 131957302051044) (lf 3506545)) (node (node (lf 127555698237606) (lf 9150666020136072118318) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071978770998050958) (lf 8117450199120411656248) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 134706416615636) (lf 107213659013160))) (node (node (node (lf 3020136461) (lf 7600815242275805528080) (lf 3020136461) (lf 3020136461)) (node (lf 35737953542185) (lf 9150548940839411433544) (lf 35737953542185) (lf 35737953542185)) (lf 8389369947) (lf 17249018049)) (node (node (lf 12282159239) (lf 8043555121041219354652) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 103363488743436) (lf 1564855) (lf 1564855)) (lf 16040911015) (lf 3547567)) (node (node (lf 270365) (lf 9150539916047970631720) (lf 270365) (lf 270365)) (node (lf 13490503876) (lf 115461338054716) (lf 13490503876) (lf 13490503876)) (lf 16040943823) (lf 3375485)) (node (node (lf 1417261) (lf 1116998268757737524) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 9002920938456868274236) (lf 5436416017) (lf 5436416017)) (lf 2039929) (lf 116561319460916)))) (node (node (node (node (lf 1138823) (lf 900827140743299136) (lf 1138823) (lf 1138823)) (node (lf 855780147877691534) (lf 7822320307239519846454) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076869) (lf 1044942872669454404) (lf 51133264076869) (lf 51133264076869)) (lf 16846315739)) (node (node (lf 11745222795) (lf 954842291477315600) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665770) (lf 13154902084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1585317652275527712) (lf 3490077)) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8117477196528920117260) (lf 1728707) (lf 1728707)) (lf 136904835899593) (lf 3293523)) (node (node (lf 30239724216359) (lf 8855301941074556616748) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315480645) (lf 14093533264) (lf 7315480645) (lf 7315480645)) (lf 7852679251) (lf 900827137522073616))) (node (node (node (lf 13355901063) (lf 963883583041880142) (lf 13355901063) (lf 13355901063)) (node (lf 133053390676114) (lf 8855401027962940342330) (lf 133053390676114) (lf 133053390676114)) (node (lf 12618104419007622332438) (lf 945866977925791818) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1007735)) (node (node (lf 87970662170764) (lf 8855301925681393827856) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723570860085) (lf 1044912086343319560) (lf 68723570860085) (lf 68723570860085)) (lf 1925315) (lf 3260715)) (node (node (lf 12684861581) (lf 1080949680798302236) (lf 12684861581) (lf 12684861581)) (node (lf 118210990497927) (lf 7453313359374526644262) (lf 118210990497927) (lf 118210990497927)) (lf 15906726091) (lf 3228003)) (node (node (lf 1035927981531652230) (lf 95665833541678) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249052440094292082700) (lf 828760193340211250) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 68727597867093) (lf 954870333855924252))) (node (node (node (lf 11476787339) (lf 136352529088632) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 8855401031261475225664) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191309338) (lf 1098999263142838360) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2105473)) (node (node (lf 1745053) (lf 981863891926204432) (lf 1745053) (lf 1745053)) (node (lf 106115557073053) (lf 108857020432392) (lf 106115557073053) (lf 106115557073053)) (lf 2007269) (lf 3326265)) (node (node (lf 1564833) (lf 7084387486198430908456) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 134152364916786) (lf 57729259986953) (lf 57729259986953)) (lf 131957302001836) (lf 3277173)) (node (node (lf 90068884478223274941366282) (lf 900819985864507444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 1098979471933440056) (lf 7583965263) (lf 7583965263)) (lf 8121147447) (lf 94566321848355))) (node (node (node (lf 95118293082253) (lf 6420241635954756255760) (lf 95118293082253) (lf 95118293082253)) (node (lf 11511308765289750364200) (lf 1080977168588996686) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 6241820701) (lf 3187075)) (node (node (lf 1515681) (lf 7084333436405832597532) (lf 1515681) (lf 1515681)) (node (lf 11806492703664705601592) (lf 9395961868) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9076870068535266164902) (lf 3293509)) (node (node (lf 1319069) (lf 1080956277868068904) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 129754989428796) (lf 1663051) (lf 1663051)) (lf 16040714415) (lf 3473789)) (node (node (lf 59927477723149) (lf 109959484866612) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227623530515) (lf 1098981670956695612) (lf 63227623530515) (lf 63227623530515)) (lf 66527500640313) (lf 13087244340)))) (node (node (node (node (lf 1597579) (lf 981891934036115520) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 9150539923744552026166) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 8707809066472044118084) (lf 134705007206611) (lf 134705007206611)) (lf 16846119099)) (node (node (lf 13892968591) (lf 6863008529720864587792) (lf 13892968591) (lf 13892968591)) (node (lf 7010609527555859234970) (lf 1826896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 843877) (lf 3522847)) (node (node (lf 10478164998020239958042) (lf 7896071240443822080028) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1026937276696404162) (lf 1062926485121794060) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132506789159081) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 8855392013067104190508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480589) (lf 15838576720) (lf 7315480589) (lf 7315480589)) (lf 16846332147) (lf 1080971122617221136))) (node (node (node (lf 22541129293829) (lf 963886881576763476) (lf 22541129293829) (lf 22541129293829)) (node (lf 64325524332597) (lf 1080966173472718906) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553853078) (lf 8707854105766852788298) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105595)) (node (node (lf 5570256915) (lf 8855337954478412857360) (lf 5570256915) (lf 5570256915)) (node (lf 35738221977629) (lf 13153894408) (lf 35738221977629) (lf 35738221977629)) (lf 7852597349) (lf 3359023)) (node (node (lf 8117414157133615939724) (lf 7822203205952626606120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 8707908129171172032550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941613) (lf 3211625)) (node (node (lf 57727112241161) (lf 7822284274044454305838) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 7305757431078695960632) (lf 44535523139655) (lf 44535523139655)) (lf 68727329300565) (lf 1116999920441557020))) (node (node (node (lf 13624500363) (lf 702640710196887568) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 9150666030031676768320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9224371956933029675162) (lf 8658067521)) (node (node (lf 5838659603) (lf 6346436651858344083484) (lf 5838659603) (lf 5838659603)) (node (lf 103916332482716) (lf 5906235400) (lf 103916332482716) (lf 103916332482716)) (lf 7449927751) (lf 3522875)) (node (node (lf 1564827) (lf 7822320299542938452008) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 12348686392) (lf 57730333745221) (lf 57730333745221)) (lf 7584211023) (lf 3375481)) (node (node (lf 129204361732267) (lf 864793387331960884) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965263) (lf 882808886426894396) (lf 7583965263) (lf 7583965263)) (lf 16712130791) (lf 900827139535339566))) (node (node (node (lf 94568470126730) (lf 7895981161854204739600) (lf 94568470126730) (lf 94568470126730)) (node (lf 12416639145) (lf 1080980467123880020) (lf 12416639145) (lf 12416639145)) (lf 8389369941) (lf 3326211)) (node (node (lf 6107144219) (lf 837755296490618908) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118368) (lf 7231952416195958210572) (lf 869299194305118368) (lf 869299194305118368)) (lf 66528037642281) (lf 3162443)) (node (node (lf 1581217) (lf 837764092583641132) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 13154058308) (lf 129207314800843) (lf 129207314800843)) (lf 13577312605488510992464) (lf 3383707)) (node (node (lf 15906218155) (lf 1117009263874179124) (lf 15906218155) (lf 15906218155)) (node (lf 120410953392339) (lf 9003002003250161090620) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445145505848) (lf 963877534855512118)))) (node (node (node (node (lf 4630585349) (lf 927851487487967304) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 7379562422871689527354) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832804037) (lf 1098986069003272260) (lf 14832804037) (lf 14832804037)) (lf 68727329235005)) (node (node (lf 82209907356971112272592904) (lf 9150404794865009737744) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227823600260169882) (lf 16376127604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1892581) (lf 3309863)) (node (node (lf 10537361549) (lf 864776898684125212) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 101166210285606) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 3375457)) (node (node (lf 100616656707719) (lf 963864886579478572) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628113) (lf 14764703832) (lf 7315628113) (lf 7315628113)) (lf 16577880243) (lf 878297595318222876))) (node (node (node (lf 1138699) (lf 116561319788628) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 8855337980866691924032) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 1062970465587003472) (lf 8120901719) (lf 8120901719)) (lf 2105535)) (node (node (lf 1466515) (lf 9150512881256066826256) (lf 1466515) (lf 1466515)) (node (lf 68723839311901) (lf 15570108424) (lf 68723839311901) (lf 68723839311901)) (lf 15906709733) (lf 3375413)) (node (node (lf 516129) (lf 864783491727261736) (lf 516129) (lf 516129)) (node (lf 1646665) (lf 11409227818) (lf 1646665) (lf 1646665)) (lf 7584194605) (lf 3408241)) (node (node (lf 12416524455) (lf 7896161322331974303790) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758518798) (lf 846777890921480248) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 112434676543674628493180980) (lf 878307491728326696))) (node (node (node (lf 1140957189) (lf 7379400270195359711248) (lf 1140957189) (lf 1140957189)) (node (lf 31339772813353) (lf 7896161336625625464904) (lf 31339772813353) (lf 31339772813353)) (lf 761947) (lf 1056881)) (node (node (lf 1499287) (lf 774704901304713244) (lf 1499287) (lf 1499287)) (node (lf 516151) (lf 6789149493632830849036) (lf 516151) (lf 516151)) (lf 16577798375) (lf 3440961)) (node (node (lf 1826959) (lf 8855364989270316662824) (lf 1826959) (lf 1826959)) (node (lf 57729796874249) (lf 134152767569976) (lf 57729796874249) (lf 57729796874249)) (lf 7449731119) (lf 3539321)) (node (node (lf 837765199746654346) (lf 102262903357492) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 925777) (lf 9002902924058358759484) (lf 925777) (lf 925777)) (lf 16577880247) (lf 107214866432052))) (node (node (node (lf 1140973575) (lf 7379481334988652527632) (lf 1140973575) (lf 1140973575)) (node (lf 136902151184553) (lf 1117024657305698416) (lf 136902151184553) (lf 136902151184553)) (lf 14832845012) (lf 3293449)) (node (node (lf 10537361547) (lf 1080949679992504348) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 7305757406889440149516) (lf 1597507) (lf 1597507)) (lf 108807751488355205487591464) (lf 3391821)) (node (node (lf 417827) (lf 1080958476085526572) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 134153572876356) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507192107241) (lf 109964249595939)) (node (node (lf 12684992653) (lf 1117024657037197364) (lf 12684992653) (lf 12684992653)) (node (lf 8929206032956583854226) (lf 8560181070686570725444) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1121531563521933496) (lf 878307492936286266))))))
set_option maxRecDepth 524288 in
private def p17551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbde17182f688b7121c22d4457890e115a22ac48708a91166243845897630c345d84ccb8616332a662c27b19891cce26587328d33122434c46a985ce1aa2674c4c10b85339e2b2858899cb02c401481aa848f034c06f80e113aa27ec2e9824699c70304068415f82be1932666c49f098a33340d54ce1899e0622351c75b0d451b163ad86c499bf15942c14cdd83a60a5a66dc17501613366278836c99af06a424f81888ea316f418a86ef0ea133560b982fa99a705dc17d4cd1805233240d54ccf89920c72666c03106d1332e01884ed06793326049808f00350c561808314830f12940c34cc78956004c0d54cc585ce176c06f82549987198c2484cc185d2022c337432d81c20cb265fc0f5022d32f60b3872b022e1a46373869099770b9c06f82509973196c2e885f1196f1c8c3acc75b0eb132d6271851c865b12242f0832d086d1cce10181868d6712ac00981ac85370b9414d40418a4a010424e81cf0e661b6435944eb81820ffa273c4eb09ce1932659c1d305310ff618780c107f932c618783fc8e73134c01284fd007a1ce433fc71d0cfd32be06f8256995b0204106429d85ca0a72655c101026d32a629a805703c5329e32885b10c4902be0b8806f015d08561748214994b0b8c0b982f69947133c0c54ae395c62b9c0f58af4994312e427e4c9f842215b62b685690965326e2148446993305f402081d09637326464d8b07071e2c6a64dcc9919360e345844c9d86b612e418a4c9b872632665888b0f074a2c0a64bc6410c6e180264acb23036e2dea610c0e10869288617285970b360a7a3aac39507223082022c17d008a0742397c1ff03151bbe38e86ee8d6f05240a980f08d5b13440c4469d899e170a341c4ed144117462218490896b0fa40b5865f0ab20b8404082870e3e1c943bb87450d261adc3ba86830e86324c10680a3014a15e42bd81c909aa008c020801d0a4a12d40e886b10d5a1c743aa86730e5e1a74006849d032e03542e881470c6a03cc302829c9927156417080810415324632986070a76119c31385790ed21dac39f4c8f811602ba646c5590a7a15e2178c65705e1322e32f83e9092532260bc82fa800701bc03680030052006a35ecae903fe2d82059c7610d7902b6059814d0159091616f82448cfb19f43754b4585b62d12643c30b0056025c19e42278036038c1138254990b01341bf4c838db630d63bb86b69823124c08a8c038e422c5e3b5868a961b038407842fd972e0e3c5c2427585c6199c13a82fc960b2c346088b0518052c365868391071e2c5a586cc3507522c3263fc2e305f931ee0a180a2960b0e5c1c78b0498eb15642bd4c738ab2063c10643c78916025c1e34c6d82da2d1462bc493171b1b8c393c7290e4d2d160b682f496770b7c0c78559041a05141234b2b81be05dc13980f0964f182c07d829095431694063822c8ec7022c0bc80a8864f136c01383268e6b05d4078467d8ec619f2301c5650b0d17fe30186390bfd1aa62f280eb04a91a862c0857f0c991a6e2d18617045d1a662f280eb086919c60a6814b042a191c12b466f8aca08522c5c4c50309161601681ac843f03bc05dc0ed02c1026e2c2863b0b15001e30a8298800b001c002821e807302f405d81608003026c0008c6d007231bc1018b968073007c01c8b7d0133132c0c5403984062df2000c081013600e401b8083013201ec0008c7a878f15bc1e3421385d2084a001c11f024e01b40b080bb00e6006c08f812718ad00060008c7f18de13440ff81e703ea2d9418485370df20c7420086711676047c093806d019a062400d80030cde1a645958a9f1542315a34cc4b50c3a2c9c63a40038d52000c59e4671896a13545c686990d3619bc33887350d5613f40018b450bd22cfa10fc591043d19e624583c6832b036c0b04001800231fa004c6790d41000626883090636320c6398009000e000426d8195064a1a7c37ac71d0de9320e5ca83631701320631a857b0eea1ddc39e46f78ec21bda379c66f0de52e36003800109aa0652380c7450e011be618486f896831d843544b3b972e13445b28b3b061201cc18e804d083e108c5d3839317192cee30e84b509a20c24039831d009a100420f8b3b0cde31d4593818896771aa40018b3b07262d02001c007000614940e74b278bd217ac5ac81bf164d31fe00f8b7498fb03840b046cf8cf21b3a63ac7350e9631d263dc09b18d931e6269832498ef13f439bc6710e6d31d627e849b0b7531ce5ca8b2518e307040c44c6f89a2062a636c01d15d931ae573820115e91be626684230639083e174820e8ceb19d437c4c6989aa13f22a7c72501d31d1434140e581ca03a400d454b8a9e12842a540e381ce038c00d40db81ba036c00d42fb85c60bea633c081014931962c384bf0b11288601881ac941b0b2c0b982fa85e70b6c179494d817e08b22e4c63f0c76075410945c58b92128c2e2494b929609a412e82671299252e4a58a0d04be254a4a5c26104d6252a463c2ab1441230e463843f1185318e05f8c618b3608b25ddc14b02a604da5d9c16f01be03c25d8c0ff02060e0a5d7cbb117662ebc11a8bce976708dc1188bb297632ec45dd823317dd317e2548225035d317631f863702020a6a62dcb6f0aea2db245bc3df07ba0f8445b4c598052315e01681608c7b18f431b810d08ad31560f781eb15c5) (ReplayFast.packedGroup 6 0x279c0b58d2a9a3f05ac1b782a1059e0b2c68f8a029a7301bc69c4d1b8a762e5a0e5c9ff07be280c4ff82a108e2072c4f38d0582da34120e5c53b08e2197c1b782a1059e0b2c4c089dd0c12346c66e86270272224c3b386d10526072c4d6812f0ec534e604580a899d733ac2bc4cdd8cbe33745a24569841e08542b481e29a6b182c1b8844e93f7038c12b46a588ea1a921b7ca03120204fc1b7898105b227ec4ff8d2f8cd23452691c61708b534560bb8d2e93f711d415086a5112605e44fd83d71a4527ee15084750a7a19540b38d148d4b059c1f48061168a342c392814301d2028a1b7c13f1a7227fc6a0836f07ba27b428b8d3501350dbe69c89ff1a82350c1698cf5135a04fc4fd89ed06de1a926a2c545096527f6035801a93f7145c100809a86df2404501847502ce1954249871f0e0a157c04283bd077e0dbc1b8832113fa27ec30b810d08b611641fb84849a8704fc33481791a5d35064808a0308ea19540b382a111260f8403184930e422c5c08e4d3f81ea11d40b38721162e018c08c4d39920234e450140a982ea02a269ec3e91a0934ee06f82549a7311d432a816705420f7c29d8d159a2a124a681c5571a0534de0408d1185e634440514d35840a02b2699c089016134c60e982129a5f09f463f4d2d8c4e34a63488772827f34a409f89e702da280c695c2a108e23412694ccad1a4f0f34352c9f3011a336a09fc13f0cd21a92692c3cd1a4727cc690c08d0161347e4c089dd1a3b182468dc65508e2150468cccdd092531ee63d81189a2f138c0d5418589960612689c4ed0675342e0b38d0a98e7155c4f949d58106155c2bc87470e160efc18f83668afb0ca41e48647086d15de2be862d0aed1dbe0b28d16827f27fc4a38a0307be197c150853b08e234542498b45027a04e409f816702da224c48089e7059e0b2c595898113ba275430486270ece1dbc61a86d10e86344c63982930af226b40e485510425345639087250e761d0c68a4d178cc20bca68ac6270c6215e2689c07b011626b42ac81cb0415344634286e29a1f022c1094d0d8cc60bca685cb4518060462684c7270d71341e0458cf29a0b198c62b82f29a07020c1de4d0196f20e745784cff87362ba267ec1191806124a67dc55706420efa678c6e50e9133ae67b84948d4b1a94608c47114051a9650186a513ce304432b82a102da33c2352cceb1406240423a89011822280c35289e70cae05941508cf185e61b8c3938cf0851f0a3c05289ad00f6020c0e982130ade27ca63cc5570af51a963528c7899f3124c67bc7270e8d33d604581d319e7159410947778ade084a352c901140611d44808c11140633bc35681670caa096c4a38777156e2aec1a8835709261a940de4cf187ba124a3bbc03b0eed33be0ff818299db0294343c6870af527de06789f699d70b3c0c14cdd8c4e32fe39d872099732d14659c54f014932be2628188995b0f844494c9f96ba2d4c1d48ae4993b040c4fe4c8d8ce61a5263cc17718fd31b605185790d0f1a1c3a44c678ac60f223a8c4bd0ea130464f6877b8d5a0624262836c8ef30ca421b4777815a224a3bac0c70b4a08ba352c7270d4912d631284bb0c4d05f617284b4808305f4020422785ce089a3b5c4c70a8d1da62218cb88ecb0b9c657476185d2327a39cc34f0e711d6e0b38c108ba3196c2e847558ca6323216dc2db18d91d3e1728cdc8e8b0e5c3aa4729803e327238ec2e119591c6e1748cb285e30b6c1784671829e19c2373c30318f10bd616d82f484170b8410541d182fa07420e7c17d039d0dd61828374851f05a4633419782f6065a106c2e10419090e16f824284830b7c120422185ba0a3a0bfc17f04410bbe16d82ee85db0b6c17643f3860e0fca192c30306490fd618383f48d271b9c34946e58dce1b9236bc6e70dad1b2637386c88d771b9c35d46a78dce1a9a343c6e70d0d051e39481468d1f1ca434747038e521c0a385c7290e151b66394871a8d0b1ca4342400d8db20032340c6d90d0119ce38e86728e1f1c7438747438e8a1d0a384c7450e111b063ad86c08e231d6c388473b8ed61da238cc76b0e311bfe3b586fe8d2f1ddc34b46778eee19da38bc7770e2d1c163bb87048da31ddc36846c38eee1b0a398c73b0e9d1c5639d8714893b1d8424e466d8ec219b2386c7610e1918d63bd86348e5b1de431a46978eea18d2306c7650c191276396849c8d2b1cc424e41478d2a051a349c697028d19de3498146801b19dc00646738ce60032336c66d00191a2e0b384930e421dac3458cbe999f107c18e429185ba0a42149c2dd0525330e1848cce991705b46614c2189123082275c30f09d52d160b58c8a8a53198c5a240458a520112642c30d19092c9e16e8b26864f0c0c193466f85d219ba003c2e5000d084617482108797122c1e5431b86120c6a229c48708a50c661848318863b0c2418e431786120c5a1bfc30d06fd0df6186837c878b122c1e243c389160f0a1e4c48b0791094e173825284af0b9c12b425985ce096214fc2e5053d0a661728298852f0b9414b433b86160cea21cc489087110de2448436886b122421a425185ce094212ac2e704a9172604785c8941b0b94506433d86160cf219cc30b06710cd61858334866f0c2c19b4381861a0e021c1c30d07050ffe18783fe886312242184433891210ca17cc2e305f1)) (q (ReplayFast.packedGroup 6 0x17ea6cdc4c3199d0b5609a82d4883b133420e831c9b3314bc2a34d8f85ca0ba46c74d978996080c0c54d95854e277a6c9c13101a136462cc85c691ef23e447b82a91205363e02581de9b1b164c05c83f282b7056c0a780f09b170ae41784d8985ba182434b4d879b0e278415489d89b0f0abc15c8a1e8db70aa406c85d30432097412282f10d861b6a6c2c6611a2305a46884d8391f627bc15989d89b03199428a85828b3f168c2cf42438b9e0864130824283af182431341d5803633240ea419d842608540eb819d096535660428d589aff0b145124d7d8c72191c2c146d98e4e1b642498139089d28ce23086070caa059c69282c5146535ee0bb82f699430d5c6504d79821a185c22b4c118caa30426bbc0870112006a6bac0f50c120a426b9c65508c2124a6b8c45f06e20f346194d6f859e0bea092c16b07b204926b5c16b07ce125213fc27f1ad535b610a85690c76283265fccbf0c5135ae3338c7e928f0acc4a347698b5e1da263cc4f718f110e607584389ad3181c5014c378b9a17d2602cb1b0e8a30141d48c36925711c4239845f1255359e1fb8430924f11c4239846b124d359658d853b0e8a30da6b1c2e502020582536c101053922fe45f88d107b229b245fc3e907ae22fa4d0cd63134127b606c89ec9ac70fa443d4d0d82da343245ac3cd07c20f7445a489f84ba227a6a8c1630ca6018c6a84c7b82c61a143478c7a9ac3018c0b183e11aad357e041816307b2355e6928d558a9e028a6a7c1d30539352e06c85d3028e1b1c12241a38126068c10a4d478196006a1b7c63706dd34b61fb84349a4f008c0cb49f38ade27ca68cc6070c4d26064c081168d37190434d82548e131c243924cad859a32aa654c2510bbe08ba64ec219052108a605f822898eb03ac21b4c11892228ce65f86249407195468c49ff999208524fbc30f061a11524f9c097042927b62e9824493cf0f1c654877693bb18243038a32912709c463f86390c76224a4d6cd290231260634786d4928f03d43048d2d02311a2e23a868a83ab0754109490181c21de231ec1990422083c323863c9127066410a863d82b2095a1b7c10d06de18f23f6c2c918e91dde04b87768eab1cdc3754247831a13c40e341798c2a076c14e413f85ca355a096c155016101ee0968d2700f504b644983e100f704fc5b28179130201ec09689e680f705e44c0813f00f634ac501824713fd05e60bc848900f51c6606d80f085fb0bf45ba4179920205e4501422383b2088a0bcc16700f604fc5b282bf13ce34ac0bc89fe8aa31c44391431382de04da147c7190e4107be1798119032b1a3c37141258106028a03dc13f00f6279c0928981025a2d92092c07b112615440ca806d00b605ac0928c111725065609f8b6513ce1fb40f789ad032a27741548a0283df2bb40b581ef13fe279c331813f16ca280c15489dd08e22e4c24982db0e3e1c9438280e9051e0c4c4a381b9195e2e52189c10115da04fc3aa8545193a02046678b75072235644f985630b12145c4f6831313ed327631b81f705391d565768b9701360ea40c0851706362dd22a8c90100f6279c09f8d4b16c901ee449813f0aa2355450189ff00f62604123c53d0a962e5a03dc13f02e60bec31d864f1aaa27fc501816b0eaa26b463a89dd048e016c29d8b9700f607f41094247940632745a287250e8614ec5cb85790aae27cc1e3852f048d15462a8813f1a9227fa2a8c551112531d663a81d305f605240a68cac9a63190c69845518aa22402111c223003534ae3348c88852703d414940fd81fa03fc00d41798cbe11cc24987210e4a1cec3a18179027e0bec501863b0a7615e431885570ab2189c4f989ad05660b1c0468d469907038421b429385660a4a639c55901021c7c3928c3501d21d0c6498d4f014531b65788ae9071a2baa03dc07b012e31cc636419582021d3c64180bf199104b615e8a02824b279c33187ed08ba049409684930e4a03a40518d2b00f6020c4d689f305d2122c0ca4d5d838233826adc3711ab3157c1de4d578c220a6c2cfc59f0c9935560b98d538cd20bea6a7c1ed0af1091e16e80970ade0854174813f08e214ec3048b4519ba1c8c15486c513ce329413e825b02e606342458273048e1a0c0b08bb10795347e37187270929320e0808d1e8e931d241d3839516e51d265bc839117111cf630a829c83df1d544f3865f0ab2016c6a7898103de15e439e8749186a1b9464981e91a1907be0f781ed1a1a320c6494d4f8cbe04fc6a78b4508d627da3aac65f14061d5402d8d518a7635323aaca0302e6197c09f8c9d168a1c946a787430eaa260264ec13f08ba118464e81369a9f156438f8725186a1d0c6498579039214dc1034d4d810215646364d4b857e280a6a4c66919a534fe0b18d25056634fa6a3c9811a622772695c081014515465018473168a1c943a180e90e422c5c32f80630a76058c63d80a30af20b1c159807b010215444c089dd1a6226b2692c4750caa124a63ac1d30c6e18ec14e81551a610296392874301d21c7c61a80810ab231d438e81b70149347e0e98cad9a6231f6321829c85271824149436f95420a6a09fc13f06de32b40b88d24827f04fc501448980de02b20e5c48918f904fe09f89e702da34aa09fc1cb1a5e04fa656ccad1a3d350e39d86dc9a3f347c4494d418192006a68fca031a3e) (ReplayFast.packedGroup 6 0x19541df4e5b8b6216d44644e599cb20ae415f88569cb3218c15b88949137173444d4e57865600ca485c2af1215395646a847510c129f61e683dd103d13962388a7c867b139419e4e538a76349256bcad708b5394629d8a02985302341e24ad788b20fec2424341868230a456b4e4f923e118c52a422781ce089a71dc7e1103616c440e491185460adc15c89108297052c71d482990523936222843f1045284e1348a129053210c21e88289c9702fc7258d76832b06540894e4b896208b214fc29f05a52c762dc8b1c9c93203c3d582b70fc5011e024804702c1391e01583389c8b014c0b0473599b6056439a412d829204b2721c3cd102134a6303846901ee34a2720cce504b115a600780930ad11a3607a85b51c0a1a340894e3f81be09dc39a4d29822e34a46534e3d99860db271dc159016138e628b809a9c0703d4156811693032fec15980f5130115ae2b58e0280ef005c03b4e37858a238271ac19b0065224e27a8e3488630c3c18584308ce30c3c2d284b284e309c444981990ce138d613185f687f30fe46104e3384ce362a718c6551c61300e2d8865b180535be0b3885c98af05b415b8c568277173c2fb82191ade1d5c09d86c3158d38c6238848c9c5f16d42d889689807123439187210eb21cec2fa862f194d123e601848e94d7013c0f04a6594d629942da89ee9c5b181c07b86251c5734a408b4e279c4e270c714c5b900f5250e2d885af1285389e2d885af135538961e683dd147534661e683be8db3346436c87709c471b141224c3b8bd630ea710c0eb04b132fe32d85b108ea1ca41628cbe997b32f42494c03980637da70fc73b0c51387623a82bf1915386e2228c3a98af11cc62b82ee9c33197c24a4e178cbe12324cdc471133530a66148347181538560758256813f153c04f42f1820208b414d4139857e0bc208ecdc711d5046e08d813902391a2e32a868a990f332c643820e9c270ce4049820e93e327c41ec889091332264130888a90cf21a41eb88669c23196c6b74e0f821a0a7a706c031035522f61e688bc9c170f645224de98b6237a214ac155052a083a346c6c10d19382610c8ac69c0318ec32386008deb19fc358469f8d3e1bd41934dfb872e0ef268fc16d1a3d0a5614a80530ad1369e0118da69917322c5c682ee9a3f198c68f82ee9b2325f44cd85b1133135d631d86470bf535be2228d699bba12522fbc5cf0bed356e65b84949aa314ec49a498f931e14ec4c84d3d8116083a4c2c98505720a8c4c44985930a0abc4c84d37809601d261cc5b90b6a269258ecc2518720e4458e4d35926615044b7419d8ada0672020c1ed0081089e25882268b7712ec2dd45d18ca21742692c4611ad133ee1f18d50999b05a469b4c7589a23332345c2af0d152b4e2098ad298cf05ac7004c2d88c637ea607c0851ab503ee07d8d348d4b0b1c3524bff87aa33ea5fec16b1a79105e20b8d90869f19a463f40e781ce0d3a3b7c2bb0edd13f60db84fc97f70acc6ba472982ce3492180c3010e512cee13285cf16750bbe33182ee95b302346334ad3897a0d6418a4ad18266034201cc03901a12b362f28c7489bb137426f864c9597130c18d4ac982e635ba2e8c4430ba12b1e2e782448a37074c63643bf89261c241df434b8956129428d4337805e0cda1a0c34106aa0d2c5fe434195a20d0456543bb805605821a7c19f04ad0d2604183d907750d16563834515b20d3c5694345958e0d14564834915992b1e5638ad917f62b4a563c345158d2fee56c835f17f52b4e5698c0e95b30d541ad834718592b4e1af834b17fd0d165698ad9068a2b3a569c35306822b4a703c59f045d37d621f8df487270e4c1d2838f17c90e4e5ed839317a9381610c823a9c07159c2594e0181020fa46aa8b4485b7198c16d4dff8a7a194c2bc4dc78cce371a6fec5571ba537ee07b8df69bf3059c08b4df782ce04626fac65b186d14a639586e50a5132860fe80748eab1d546504963887e258a6f9c4cf1b4937c605f80d09bdf132418d4ded825e0b626f5c22d053d29f622f8a7c8b77186c2dd4de98b6a29da6f3c4d1063936b61ad8dac893b05b433182f5171a322a1f8c66d07e212726f2c4cb03ee062a6f1c59b1bc302fc1174ddf83ee328a6eeccb70bed376e0ff8ca29bb3121c23f4dd78992333a6eac487090518b631684929ba7197c1f48b451ba333dc2bd4d4382da198c30384610572362c6a186249b9f132c0c44dcd840206126e5c20101313726243848b0a5e0df2314c6550c5131b630b810d05391d263a48c6c9b8f05dc1408c7e9a2700c468945d188da16bc2e88cb70be9371633286009b87138419c4dc18a5e0e026dfc5350705349e081845a849309240d644fd89aa349a269c4d3069e13f26dec249045936ee07084329b73015402b829c8873179421c4db783b2042414b42d581a2005403b4193840a0b9417182d48323005403a417b82f606440c98c8c83df05940f7417f847e09ba005c00b02fd36d615489789b23131c6c8400980121bc26c7c1f51b1d36ce00a80729b630b9417382289b53008c01e4cd78bde13f233ecda90cfa0c52543ca8719ae06fc0ad4daf8dea1a526d6c1b9003e369a66bc2e705d2335a6d5c4a70a8d36a6012803c9b4300946d04da78de21a0401e4da5837e06226d1c66d1b4319ec01e4d9f89da00c40d74d9d8a26))) (q (q (ReplayFast.packedGroup 6 0xc3432f870913aa14dc17e47098f1a05ac2ab880f0e12206c58ac44516291c263c6880f0e12306c40a4c538566075a627c5cb0b9a320c40a43cb8ade0f2a621c7ff0c0e184c40b43cb86160c3404b83ca983717642184bf59886306c2068c4e905b0c2c1878dba8b6b158c1e14477820627da232c47708ca2122189c3130f5d0f16184830d0e890c4e1898155020620e4185830d078a35c4416439398ba3352189c7e7062612c425285c7107e27dc41c83930572204c0b98d5308ce386441d82410a7616d46294393907e27dc41c8309061a11846cb839317e9394e1ef853b0af1358e0b78d629b2b0afc0e44911839224446ca4e4782ee19a41398c7e9c8b35143ba8cc49beb37d42424e1f83f60b621ffc59d07fd347e22282691a3d25a623a816714051b76238846b12d104e623a8139057e387c36e452b8a5614b43264d19810a157c68c4dab893e36aa710c2af1a49385631c8c7e878f0f1c70a495f87b2257a063c0c70d3132961678ca491230f84448496b888610ec4b54e17994617fa673c6390c8e1622005c289001607425ffcb991722104c5ba4709810610f45ff870909292736332851319cd099613289cc8b0b037c2c241e9854207a457145e58bca388209dc4f5027538360118e0c9c2b38546654e0d836600f2228c53308a20e0a6e8c50b174d0df6228837c9213107c18c48f783320852122c5db04891de613e8d7a823303d415981188483199c3bc4221894237420e4c8f712222f3c484414184321c8c38f86c50da20a441108141039209040c6821087f7128c2a342d782e63832083c10707f6115209ec2d705f5029e29f8e168143028409e80a68277111432f83e502752c7e1ef8e52889f020c58f428f88be0dc4249828f089d0be633482f89c5f0f643944b1b87c22c6a0f8c0670a8207c267bc3e919ee2d12639c2af0d7d077e0ef804f1c89252632f849507d231ca4a1c943129138a629783829c3312bc25285469c2b1a6434146018a2a199413c86009c0b176c3b24c0587be33c2361c4c91b311afe13082190c1216c436186bf1c091b0e36186d11809304623a816718212e3624a8b8d1cd5348e2708334935b018c4d6410b8216348a706c2cf1aa5374625685c6935b26b4312477985020be2266c5d90ef10c5e26683169a47041c00d4613821a348a307c60f0c2612ca6dfc5630cf1015602a8382815f02340574db589be17742594dad809a01ca389c70d0e253616268831a9a8b17646104cf9804636b22a8c4c5031510b670c8551085933c632f849298b3150c6a24c5580ae36fa628c03118a106be62c81ae98a313b419c4c4b8bc210da618c5650cde30c41084c45835a09343264a6594ca16844f585b114c516d6622883f109e16d43f74c458b4220f42d887e68b4316bc714459d8b4216743264c31811e078a612c5970b2a193260ec163058e018408c4c0b899e171a5d3c5d70baa12ca122c27b0ec9086e10d8244892b197c24a4b7b86f20f2a24ac16b07d212524c9c5d9086d26365d18ba7081e2dfa4b2c96512ad25c6717897092fb361c4be498b81920ba466480fd02c125c603d89670b7225c24c3c27717650bce0b482f292fb290c1518a2a918f231c4c5897d0546261a4c5c2b5054a276a463c98d118e278a4bdcb7b12f6262c15c899296f72dec4f082bd13dd2dee15a82c314852cde2548e46963f0f6c6c2497792ee36d44c1496592ce13d44b2437d8a660df258ac65907ca37422fdc6370c8217ea584cc5b16c92c1632186370b0d2c0e06f8258929f23644aa82b3129d2b6e32f865514b12b4e00f8ad287f317741fc4a678bca38521f8c4ed1c190c1e18383f093ab0f6c4ea4a5f94be2c2421d8a6687132c1456d839b07460e2458144918cb61242588cceb0bda17bc5d54b098886297e531843f14bd2b6e56d838b073a301a56dcb09070a2c4255fcb1518620e446054aaf87420e9c5ba45798cbe33e42bc435f86be39aa554cab316b606dc58f41b5955e06d45544ab1957e2b6c0da8ab0957f06e40d98b3689f713ec27c8a7486bf33c470b432b86560d9a1aec08b19c90d461a8834086ab0d541a8c35f06ba0d4455b435f95720d645ba4355983a2e421a9c35315722e541ad8b7486a70d541a9835f156d0d5655f835516f507be15381ee94bb0f3452e4c1d95760d545bb4c17988a30746128407182d311662284050826312a622cc51081a311244cc5a511312d0e1c4839b16e507b659c81ed16dd07a60f48c55168507be07a81ee9ba3386427a8dd09cdb03dc2318df89cd7198417a4e178cc215e2686ce1719ef33dc2bb4ceb96b22e842f58ba297cb197c6754bdb82da198c24a8b8d1a192f565ed8399070e2f525edcbe5070a2f6a734c30b06120da2733c30b06120d9a0e9c1d302020b3414e4e6583fe1d12715ce2b0c4d37d6696848295af041c56b4d5b8b6233f632d843f1ab637d261dc15302b2016406d4c05958e05041484b1b82d630ea3a2cb1b180a1d141d583a7180d30f61e687909877018c2398cfc832f22cc162888a804f009c0cb4bcf855a0abc48f4bcd979a17a45e74bcb979630ec61e4e638a56151a730c4611231397e0b684949ad31cec3114c5787be22ba458c66318ad027e04f8492913f196c2e6843f1ad1226606383fe9113222444c88b09113227c13482631111227e44f807a9cbb) (ReplayFast.packedGroup 6 0x1fe2149cb450e421cec13987fd0fe21fec30482af194d08760eb87dc83f732940fd421182d615e20fdc4a50315054625287a300e309c40c4404180ba017c03887ed00ce0f2c0208083106a20046e381510fca31cc419404180e21fb4033845d008205460b1845d096200646e3822f02a2075c3fd87fd0fba1fc432885b10c120acc4d641d782ee09cc06f8e1504a9054600c830d061e03cc07b80f5100e1fc422d827301be1a6a020c3cb0fda004c255830d061e08f416f804101e603dc07a8807101a200422d8dc70c0a18dc32187df1016345466982c50ca2173c65382610b6206b43b6876704221d6434b81fb0be6155c2788cdf101101063f68163079605443958dc70082034c06c821d03ae371c15982930d7e38bc3f242939c5e20ca10ec30b061e10cc402404185be19dc0a386890d8e1b54020880d0fbe0b1408b404180821fbc42782611c1101063b982df0796082417f8609056604641498bfb043208743f2807b0ca2173c62984b50c6a1574020415185be1fb40b1869301a603640eb8dc702a21fa44028c731085075e416884482a30c2c1878432827b1fa4345880480e3019c038806307961f346af87d280e3019c087801700e2018425284af06120c345758ae90a9a0e3c57a406782a21e04033879b027a1fb43c5868b0f0d04f61e58c3c80cf019c3cb866902a2005c25781d703c633cc0a6813c83af1e140a8878103ae05443c0830f061a184c3ca80f700ce1e5c334816708ba1e6c32a86070c0614dc715406780ce371c3cc41d785821e1a0afc53d03ad019e32f845d02a21e040b383cb0f220f5c24987270aae0c2c18780670f160b740af872d0b9e17343c484390f25057e304879a80cf05443c083cb0f220f5c3f68785061e0c34309879501ee197c22e816709261c8458b878708ba0b040338df682a30f2c3c8845d096200640a8878905be0c843cc865b0b9e0be43cb855707ae057c38f86970c0a0d2c3c582cb05e1057e32d848d087e057a1a5c30d061e18143058d270f290be63348a0d19aa0be43cd434985ae2834618432182e609fc13ac4a5031105460b9815104ea1e620a8c78706160c3c21c87930b9a10fc32d82710f060f2c3c8826b1c8e1e5c1eb84f71bba123202fc05d00be054472381510cd2334c3cd8dc70f320544334830d061e0a8417c8613141a1e543c0878702ce34a217cc2a10f121e2c35f878682a3399c0a8415f905a1e4a0a8c3cb02a21e641a587970f1e13d43c883d51c3505463cb83cb0f221e3c1ea830b18361e4c19081510f0230ac23a879a82a3129418484ab061605cc13f851f0689017e02e805f02be05cc13f83af02a109362a6834882bf0be423b82e90962004c00b84af09560ee42b2866905ae28340f186191862084c0d6824d02bd0ee61e58477061a38641dc83d1108e35c441843d187c2346a1dcc30d106a35c442443af89621294184830f075b170c21242f982e60bdc0b9834f013f12942578309061a0b3c097809e82a3054417c434999be070c61842f9894a005c25780750a9a0f120a8c10f059e0c4c16b847706120c3470c83e108ca30fc606838f1865017e02e801700e6017a07cc63705f5017e1e280f90a6e1294257854d1c321fb41f08151054207ec1a48cf30f7205544fb805e82a319a42b287ed05d212c400984af0956354c17c8149029a05444fb866f0c3231121a4c16307960f841d6880d100234941a4880701e627da1d6c3cb075a20d43048968875b03d41a4c06302c60c24185830d061e11cc58d8b0f16322c1c585848f0cb619541b88429080a213c4248845107e17646b340f9878a34bc70c409f8a921d1202fc7a10f4a1ecc0b58e2080bb1e341e5881107a212c4252830906160c34187816b1a8a117402e88170c261ffc02f881d0caa18242498721162e1cec04f83b901f2206c19187a908fa204c2e085af0c460e3c600432380c6046207cc05f0796204404f83b90f1a0f44384830b01f2144c28a880f0f7e00ec56740f98e120f2c4088d4508ba1e341e8816b103a195424987210e760c3c186805d102e184c19187fe813f351422e878d079620441e8816b103a195424987210e761c7c187830d00ba205c30987ff0e12020c72e8d89013e206c07c88150642203c28983238cca0c8c29b8cde86471824313828f855e1f8207cc5cb0861027e1858c4e80bf017c32a881c80bf1e341e5881107a2351422e808302d618b402f83b30a6e0ebc02e88170e12124c04f871f0e421c1458b8349077a0d1c319880f103a0c3c18686130ffe117408c87a908fa349c409863719be13c428987691035017e1e588110f1a020c1e8816b1a8a1174316805d102e0c24186830f00c61ea423e8d27103a204c302865509261c8439d805f07522dca02fc30d061e0eb4311840d185d01766a2845d0f1a05ac1e5881107a2020c3be82ff08920dc473885370c5a0ecc1d6805d00be207423f86551ae6181c200871f0e420a3c38287170e7603e41a483bd089a188c26b855b0b1e12f434a86ef0ce60c8c18a462d8dfa1c0438287250c5a0ef2738c309061a0e246a28017026201ca6a2c3cb1022005c1868d4500e611dc6b888169cdf10fc41688149a8b0c241868748990711dc40b4c5d861e111421e881b1a8a2052616c8170fc20b1461649d58a3239a2384c78d0796204440c83db0612)) (q (ReplayFast.packedGroup 6 0xc3c57f84291601057e0318c6682a30adc3f7414186160c341878bdd08522f8a09ac43d104104662ff807a801b003437d8374816f090402e40b59b2a2442054cdc700b902860be83e90149027e2ed8600808b399c2588019094a0bfc184830b061a0c3c55d8b7717360d045c18b87004a007c3bf82750362027c3f9818b0fc608b45a680b9043236840f38b410cda01140218b3f03ea2bba04fcabb06120c2c1a0827503622ddc00f8b83061e2e6c04f84bd081a19f204fce6706120c2c1a084a5031609d400c830d17462cac4c38e4901a22da421082011cc901de32086370bf9009e26d802680e30194050405f86160c34614405d903a01743d4809f0152017c05a807108fa204c2dc87e080e301dc40b809f0152195400987d50f1a05ac249871f0e0a01c4607881080e3010408c8070816b01c405a80a980ba1ea422e84611905027e185830d013e1e346148e42813f0fa41ec88190082204202fc0710a6e01743d480130faa02a405b865500be0c3418780770f1a05ac24987210e76189404f847e823314ec40c407780ee01c429b8309061a0e2205bc0710a6e01743d48309061a15043e580b70f1a01bc1c440b780e201743d480b70a76206423e88170caa004c3ea830b061a05ac249871f0e0a303c2da8810816f01c405ac53700ba1ea400987d5015311dc1e2881700b601dc3c68c670152206203bc07100ba1ea403785410f9501c6038881900ee0104721407780e2206402e87a900ee11dc40b80a9861a01046b8881080ef11c4038881900261f5403b80a900b601044088c0f06e21c1c37f83b2815301c440c830906160c3455f8c5d1cde203c40d80858a260d9203bc05d0f52205c23e8813061a0c3c693864300be004c3ea877d06160f0c4088077010a05ac056878c813f184c14787fe810b02142af84710caa0b8417f8309061e124c68c871f0e421c1434b873b077a136431183730b1a16dc34a870f013e30241c88b12813f10ac1fa80b5016e19da038c5731c3201c402e87a909621294184830d0fc2033c40985c7163901c6038807780ba04c43d440718ae601743d48477102e118470c8ba480cf05ac1f4857880bf0c3418786091885017602e8e190a6e11ec185830d061e019c32a816715b21e3403183e1128e124c3ff87210c262c5c616405d8616017c033805d15b22062033c1670caa11ec00987d5061a0c3c4088e4309261c7c3908705162e1cec6078d59102e184c3ff8119072e314a02fc1670caa11ec087801706120c34187878d00e60f843a2849309061c843098b1706461ffa02ec0130faa0c2c1868cfb18521e32020c30b061a16d2009c04100ba004c3f0804100ba004c40e87a90796204425884a506160c34162805f00ce0f4c1eb880f1032273467a8e3b0b860b645f383b717bd019e020805d00261ea4187830d00be184c40b80f7103a1954162816708d232f202fc04100ba004c3ff881d0f520f2c721868a802712c400c805f0fda08bc04580130956075c03381ad1a7a085431d8c8903f21d8a033c08b1a2a1de4054863b03f2343a02fc0770ec50176020817100ba01bc647405d8082022c02f805d0aca23dc0c3405d808201743e5881d103214f41e58811094a12bc2a4830d061e01c4309806680e31f2c40e88190ca6155c3ff82b1079e37fc648873f102e1cec23b845d02bd017e020805d0f960f2c40884a5002e12bc184830b061a0c3c02f8cc11a0e1acc0f18613102e0dc440e854d0a8238e46138c07101e0d1c56a4067902e0dc45c5405f8796010402e88111032017c3e584a5095e0c34187881d0a9214f45b78b8b05621ffc3098371102d017e150804100ba1f2c1e58811002e12bc186830f00be078c3098817103a181c721854108ce0dc432a86d880bf010425880191a1e190c02f81011bd5017e02082d100bb12c400c8017095e017469c805f045a0be40f18d071a1e18ec04f8cd480bf34e402e8017095e09c402f82cb03c6341c04f405f8116005c69c8d6d02e2004c25784ab05f60bdc31d82491a1e0be40f1405d894a01c42588019002e12bc1168d3905f2078c687863b19aa04d43b140418796017402f845d00ce01040a8821d049a05043f287eb0aae0f6c0b987bb04fe1d1c1498ac90cce374c27b807a85271fac3f285570f9237fc3f7427f88ba1c9c5a2417380ce05043f583cb0fca0f6c0b9845d094a12bc13f87ef00f6173c14987c90a9214f45cb42938ca60f2c3f285570fda1f7c6c4871f16890506033845d061a0c3c14982f10fda0b3c6528ac904b618dc31d86671a4e05043bc87c68283050463987790f790506425880b13ba2d14157814085f30b2c1c942f1894a12bc2a4801706120c3403a838885af14ec60b4293836209d2126c27504fa019c10e87b507961eb41ed87a108ba1ee4187817718fe09fc17b86390f6e0a841308c03087e30843d8421d847a08741268d2f0f39093633484a5095e05cc16b8a0d069e30c412686b2843b19a400984af095606c40d68349002612ac0d881ad0cde019c1e587ad0f420f640a68d5305420d3c12d815908ba371c3db821d18061ee210ec30b061e10fc21987b083f719640fd4151808201740a8805e83f7020c1ed855709ee33b20a8c06708ba12940a881fb043a0b3c0c5421d894a062c0b984b100321fb417d822f043a199c16b829304e6) (q (ReplayFast.packedGroup 6 0x4fe1c3813e88ab0e1c2734003870e000a229c3870d41087e1c3821e81770e1c05d444d870e19320b0c38702c111264b5896686730e1c0178338887310f4538438788720e1c6ec8a9a8873033c1c38dd5153510c62628c708857138c28f432788520c9a1c3c42b15260e1c54b442b9b92121c2458c8508560e7c1d58a8288572a141d08aa6880f175c2ea864706823602201c5b908f2189207dc0fb079a1c5c38f8e30872f13141cb400b8b2212ec30e85250b7e1d2c5a080b300150fd6048809506150fce0308d5687ab0eac5be43bb87c20eea09dc26102750f4e0b580a282bf11cc0af43d187ee10ca1e7c559079705ac1c943c5962e3072092c06302490eee2388d04805f00bc1dd43bd8a1e141c17c43b980c631ea1dbc0611a21078602b853503c10ebe04a801a81b70f7c458406980d2036a1d6c3e902d632e2025c04b19410e5e0e28188864b36bc19240ab819202aa1c9c4711ca5009e34f802686e7140424b84fe8027004c4ff4371802637421b2c0130c1d0d2e0098db48217004c08540fd802603f21a4c013174d0d1e009898a8687004c4fd434180263162191c0130e310c860098c3a8447004c1114313802615aa0eac01303a90c3e0098d76833b004c0ce430d80263502185c0131a8d0c26009856c85ff004c66842fb80261d82001c0130005038e00980e281b7004c06d40e58026039200dc01300350be600984b285d7190c2c4405f82ce017a0a8c41102a102d617580b4843705b45c640d581aa086a17bc0931c690bc60b48e6a85b3198c56d42d18026332214fc2610d190a4e0b38cbc851f096c58842278bbe089a13fc65d112509e616f8d4a84eb0a8c5e74271812a395a12fc777190d09365b3840916c102a632f80a884773554249421d81c2264a10ac65f0aae1a1c09241e387be11cc68240ab802605d46a08d7700d202aa0ebc013015a336c04489fc830f196c2fb417d826236b20b9c44312c505c65c4838516f10546209840718290506208840f0806306209ec2b313d104d6242845481e712fc2a340b7897a0c52054c16b07d23532042c6651b390116331804480bf11bc701405d8cb61232022c5291cbd01060b58948803305ac65940138026011200bcd690e41004e4168041002e12c42528309061e10ec21f8013075a20f2009c041087a10ec00c801706120c34187805f0f561ebc4ea84250f3a16a43d087b9010a02a4009805d0f3e331c14082450f46097c0c78b31165e0e3459640a9861a0c3c0b68e3304ce1b7c6a186c10f6608ec30982170f4a331410c87a2810b0a840b9405f80be0a8405b824102a2017202fc041087a005c184830f015203cc21285a9026a20ac0548017061e0c2407984250b5204d423180f71bf22c5c39081670616017c042884c80bf33c45a283d70f36017c41a413588c6059c32a8e2c81e702a40b38041087a10ec410818702fa2c7c41d40a982ce04d40798663015104d6020843b002e0c24186830f084a20e430984531006061c03b828104f601743f386db0fe903ce020843d002e0c34187813d0c2627dc22981351bc603cc3028475198a20ac3f7880d0ffa275410c80d90ba61f1c148825f1c461b4a09ec041087a399c41241358b520c34187861313ee114c6f180f30c0a33146fc86890d1e1b443b886250fde203464e87fc8083006400b8309061a0c3c3d88041106e10942d487e902ce04d442284750caa0b1471688410c2620146f18981198a08643fb4135808220dc18780170612109425884a50b85010620081710033006406780411cce0a3a020c43b019e10f4410817d019e005c23b8839030e11840878313094a0c24186883b1c321cbc6b24019819e09fc0eb4017803220b47338829002e10f46e3805d027a04d40208a7c827b1f8c1268267013e1f0209ac45d00ba198c0b684930e561b943f18d8b105500664168e671052005c00c805b08ba10f441381350f1e02a409e830b061a0f5c614881e827b11741758d050262392209acc67168a1f5c39283cb01d2049440f40b996a62d541c78b5c802f02e400c801700e6211405c87b1061a0c3c02f882f09060f34309813c817304c400cc82d0032399c7264019803202e42528189105a04d413a824113aa01740a080cf0f61050613a843d0fc620ac15c81408173006410e8134803312940c4882d08ba12c400c80b9045a078c414807b1c7e1e647348b2b0a2e017442582b717f9078e2588019045a12940c4813504f209140e084210bfd02e62528189105a09d405c82150482331402e89d5049a10f40f187e8849b1f8c12e87f2817312940c4882d026a100413a8271105201ec73481c501721de41264271894a06244168271108a10f44ea882a84e309d409a8401016e12940c4828301730c24185830f176a2eb45db8bbd04e2326c21480b90b261c4c1f94135826a09fc41681d684ff10ec21f883c826b306c13f828f087604d2147c8370882208a13fc4a513aa062213ac01915a212940c581f3031212c400c82150506371c21085ff019e070435b8e05045a01dc14f4215905a0852138c34306b22b0a126c2b700b9087606787b6816f0a8415f80b6842b399c41441e384ba1fda0ebc8370886210a0c3c43b107d05f6184830b010905ce120805d05721e820b8c01901a105060a0817107220c24185830f17b210a45e941718616) (ReplayFast.packedGroup 6 0x2d441fdc3fb0ba50d0e0e3850a84a719041a1425184a6094429581590a5e164a255c05102c10e9e255850f074e0ea45e8450f95fa0e9457c450b995e026a274c04700e512ae5e48bc707562bda1a5c54905f20d2c255448d891a230a271c1db05f1129e55b81b3164509b61368951128209a44ad448d888610ec46544558df217fa226cab316a60d645ac44399aa224ca12bcc5104ad0cde0bb8322866b05cc1328b5880670cbc019426d84da290413589e084af299c19a833709d2095a214c73d05f106d621481b5037206cc570442995f62ab40db8ade882714f42bb44118ab22f92204c53f1a69100e15682c514710fee1fd8a43058a244a1fdc2b9056e248a1edcd8712fa27ba013c429004d0f661f083cd1159031606283d707d2230219ec56f06790f1e5b28b9916962cf40058b9684570f1c1f840c591a60f6453740c3818a030c2ae822a87ab0f6c57483d516f10f6e1ed83a5074e2bd21edcba507522bc21dbc3e107be21a21c5c3df13e10886110876a858f0b1c15d89e881e70e2c079439185ce11321c5c4a70942147a1c2c3c90c8e190c2d3831286e710246234351931a0d445bb8415173d0d46209841116f10a3e1478ceb16b617a45af434790ce257c1f488668347068c0ea42f78a560d0a14fc4ad07f5097e1f884ed04bd09661ab837284ab0aec1db400b846a002a10ac2c5080508161eb821483fb05bc1a341f98ada16d20f8c2c703e107760fa8d36834b023c0ee413987b6340a096c0dd05ed0036182800c820f0ab414f40fb8cb231e2045c1670271021e1c2838b170a0e44576406f8d5206943384029825a143c662850b0b72026c0ba812d01be00a466d850501160952014c0ad010e2b2c1a8812d1c8e05d406f8087015a01ac037850f0a1600a40eb801103f2150c2a281fd0a5615ac683825907e2115468b8ad90c6e370414c8ad706d601ac6e0825b03ae01bc6f78345020e03ea0fcc12d01be143c285809b09620964271848c805305d409680df015a143c2858087040a07e404d84b11a0e09640148d1681f710e407d45e1874a2e4a12ac50f0a1604b42588e4081c7038c12a45d78dd20c522e1cde10b7f128c0c4450f8a1e021a289c51315ea33fc57645138a262dd41d48b968a270e8c1ce8b7c8a1f02fc0eb450b9c7e04b226cc50f04ba284a255c4670869101e2038dc4825b04b439a449d8b36302a084c015021237aa244c54309b111765ab8b53073a2b92220c6510b6217ca09ec13d13ad09d613a8d7e825b04b422081c501351106043820301590d4603581751a42336c2e18351088202241858a5e8883052c25885c3086d10e624e8e24820f11744958107124d04b6096843919de02b207dc2db01f510e6695828486ff0b8c142417194be11042228438825b16fc24481751a42140c2858513010e075c096801500222b2c18580c1090a0dfc255892b02e1174e47d89e1057e27ba2e5c0b5129d1226244808688d711c4239891e802f195400b8492815711c42358a4c810f336c056808701120c2c05582d48b8734cc6e14029831a2a1c096802888ab06345438ce51a2e0bac22a45b7930616dc4bc45c1930a25da2dac5b51c6e2642246c18d150e05d4096848c86bb05d41ae8cda835700a40d545bf813616e639980ac84db099c136807a8b6f0afc46f45b585720adc476459f8b3e16d421d899c8b3f167c4cc45b58886167e21f89948b3b11ac4cd459382a60164071458d8ada23e415e890282e305c45c941ef8cba07ba277c5e109dd1576172816084cb252c132448d891a33921c3c55d1af109961c3807b04da09920f6c47305b507a60f481ed15c515b615a82c10586247a07dca3b1486287c07d8a3c870b0e2c1ce838515d515ae12a85650c72191c63245658a5609521a7c177069d157e2958d3a8abb2a841a443bd8c2a18441de44c1898211942e1455b923a23e413089048a9b191c31d85fc818f031c354454989c2312a257c4751cc10d2630b8e0e810b0d24042424b849612ba175c63705d51126017833a82e705cc22441a78052069a127c49f0315092e127824b038d1136295844c8a6b024c185452d8a5a184417c40fb88e203ea299c159029a03c2295c5e30bbe0be2294c3df07c222f2287ca0704c229020a7c14f02ba02c2283c5070a1e2fe42f68bf08a1f17ac2f78bf28a0f2f145e185e9177d14060e2836c88ef06345438461049e11dc17c4135826a1202273cbd509ce2f5a27fcc6f06d9139e5ea84e686e72b4c2f483730dd5139e5f5838d17c1137637c836c89b7011c03a44d99b8a17fc263834889af03f40b044b7817e006a25ac61b0c422dc2259c26300f5042e0858456896318e4323858681cb039421944af88c208b2255c36508b1129622682e505a5125e0848105820a006a1b9c73706e50e2e5748b7507162dca17ec2fd16862e2c1c28b7c808b0f9c022448f85ce037c0b0448d82ea022c0b041dd83ba042463e8212805b0c340394029805a00a40b0448b896e31a2243c039023e058223ec4211b25014e029816088f318241598c1086ff0e041bf853308ad0e1e4a5893d00f6098c49f402f870e00ba23bc3870a550ffe1c383fe88df0e1c6b141df870e077a234c3871c0d0d1e1c38346808f0e1c0234467870e1672232c387184906be1c381ae80730e1c01c4463870e1372230c3870b3d))))) (q (q (q (ReplayFast.packedGroup 6 0x5d40148e3f04fa0a0c05680b10112392c06880c102a20c64242835300b607fc0fa83fb00aa07bc5848a61124228fc5088a2914d2059408344298b8e17fa16bc95712b20b5c4ae42a797da2ccc0db8ac4849b120421483d483df01ec4f589e111f60a9c4ec824d03dd11864b284fb0ab908e62d08c39130507e60fc823887eb344c1a243d784ba09a450d43998966274a11cc2390b6d0e464958aa48297052c078437f8bde1ce21a5c17501960c3c05843498b9e226a198c2e5021a013c1a442e787322df2163c4af1c9d0a6628c836c833306644f94239858e1632115c3d707d2382a085c471021506d60da80788443001c04c4185800e061210bc0070a95067655581b715b9001e1008006820b11c44314007820a001c24284230441065e3288622820b041437c8006820b0414003815b031a2a1c0cb83410b2a165c229836c832f14142768368820b001c37c82e7020905466f385008217117c52a4105800e150c26e84c70bf233a42c0857f0b2e13041c8837e80b311c423988dc80ab0a5c6db8104800f01646a48dcf04060d2c02a841f00b2145c1758419000e0fd41158197033a096c0fb8461021635e414c829d0912085c0aa8dbf07b2054411c86c10dbe0bba0a8c19700f615b40a8410b800e016428b80550696106420f82eb07ea08ac0cb819d06d609dc67382290b4e0d04198810b12562daa230cbeb0a8e39520cec6b7033a115c2728b6a87eb033c02a434b80b20b9e28b836c80070334001422b810a152405a8d791255054642b888b1c3a2252042c3f517250156661808500b2001c2a2854308de03bc0768d53050a0b9c295836d06ce14142c0857f0696114c1a0836502a2118402a822b09b511be0ad836d06ce14142c0857f0d0611dc2af408580b2145c71e405980b2001e042800708d3146465740078bfe090400340858a8a150c04243dd826212c20cec507033a0f840cb43258a3217fa0f5c3dd0a05002e0f5800a85570aac4c2430388421712050c65f0141092e31c824a85870c0c192406f80de299a15ac0fd026d0aae15a82ab05862892184c3e118ad016602c854a80ab01542558e28855b0f7c1f08878853f37844a680df08dd084e1688309042501662b980590996080c0fb8d9902de0c82001c18d150e000a02cc0590d5a121202cc77900b2373a0cecbcb179a17b42f78c40827f05ac6b74059800e1adc0ce85330302080c0fb829f05ce36ac3358e631b3204fc23480591976067c185429f83ee034405f82970559098e296829c833b001c299819d04c60a7c2bc80070a6606741318007053e22241f08bae853f0a7c4a6426386862d5c29b834300f6098c2f68b98833b060414f819c84c70d0c03d888902d6164c131855b0ade26a22c9c9a70822274a190c32101e115e65a88b5f046a2d1a2b9c00704fa373a2b7c15f13c9151e5f48bed0bd22fba1facabd013a2bc2003c0071b9d0e561fa83c883ab066c0ea400784021214264831d1bae14dc3618547053e14c40658277019e08b41018007016a31ac5b5839516c5009e0138b8e8adb2db42f48b7089b7136c14243af875e0e2a2b5c3df07c2234a1ebc3d7115d157653084f714c50bee6cf877705f6314424f8e1282371a3c031811a8a6b18c42bc420f85a2083a28fcb25172a06dc55c4403880624c4157890e890b080c242450f88e233da285ca6516e1140e1ef8a5c89fb01b418644ef831a2a1c0648002854f27644f082a711f50a8e4d582a31365136e29584da85f71ddc62882fb166e083a271c4e31a022e4a271caaf15d20e645764009801213f226fc13d151912162658d99010d0ab624280b5124e2daa13ac20f011f023c29a41c99b060724485892283930b141568a2a827b0b8c17280b5827a072405a827487af0f5c1f488ac827b02d409e81c8875f03142d888be866702441d7431386260cca26dcb0305090cce19984ee891336e4714412b8256048c0b0444d8bca122434c4373845225342d18a6c84930044124415188ce0ff20a0c15102820dcc20a844c86e705041b98c1e82a32fd40a88c23080a3122253c4f70aed122644c8c6d0ee911960b580a480ab14bc02a40c3818608b2226c40b182510a671484810e910d0e1ef8890836b049c26d415b82b610a40da8489068510a60da8e1702b706d43328503085211342bf854306820dc42fe815b08c90d0e1a1844d8a3e06d2214c1b50a2a060a1a7c971128601ea12cc259085209a412e8a1684b310a45048261149506d60da84e3069e11340e3855d0a1d06d60da844d0ae6071c5ac8b5b15662d4c12c8ce116bd06d6287844d038e0d3c26f81b51552129c285855d8a86151429e82648a1f1134287450b87522ac21f9c16b07e5138e226834289bf11340e387330a1512c66d980d088bb196c2f8442980f6278c13189d0827f04fc2718428889b32bc2a884b1089a145c1a784df08b90ce601781610672024400d404f805e0584027801a8a932b9c5b2809d156911361a78caf0a2e11342a884b109bf0d5426c444d995e145c1a78551040607fc0fa844c89631d942ef84df068212c229ec52b0ec9136626c853c80a7013c029453d80f6273c13189e0885304fc2144469817e11a2287c1c703050cee691833b001e02547148678889b2c14226850e8a3f1454285450f96a20f6c536850e832f39640cb885c8a1f) (ReplayFast.packedGroup 6 0x12c2016c3dd002b000c0058178800700b400181ff008e005402680d108fa1be427380b5023236da023c073005b049c0368322800700b40ae820303fe016c02a8b5116de2dc40018b490466011c0988b6b096a225450089e9135e0f8c3308ccc808f07fc0fa801100aa000c03b8b7116a22d241198b390302057402d804701a203045b38049081a102c35e8ccf16d501264ed888f13c627d447e828b0cc20bcc0b48194808f07fc5b8820316de12ec00881b108022dc42c88b5104662da42f6807b0b7a17fc3a984310d9e05fc590400380aa00440c081f503fe04b4023800300aa0334023c0bf03fe00440c082290eea08bc25484ad044e01b402480470a7a2da40e0856d0bfe13942418b6a825b02fc0a44055802207d40ff8055017e04b40a4cdf100da0dcc129814e825b015408cc0bf00220464114822f016a01b41134119802206040fa81ff019a000e08f806d06e6000c39e82f6819b00440c081f503fe002c054814902a613a202ac1f503fe015403bc6b7052d015602a80cf016901560ff825f00aa276c4f182a913f101560088181016a04c418e8350805f089414b402d80ee07fc0fa802f005a004431e82750336033402a80b4819b12dc0d28228812708dc08c407783fe07d401780110412060410181e716a22dbc59c852504ea07040cd8b6d156a01dc5b88093039e00fc18540938bd607fc1018b6f0802016c35886af0d561bbc398873706021af46678b6b16d20aac2dd40778842108c5b583a516c100be008802f0961011e1b2845b02fa115a017c00b023e049c036830d005e04b2016c003019a083a008c00b00ee062407680ef093e064c243801109de36cc17f401180ee004413d81930312128c356839719c205740fa81ff089a0ff41a9836d14ca2e8c5d58b7f173a1014230401183fe01dc076800b01de011c10181f502ba33841cb86ad0312127c25084a303262534016800b090e055402381e70022025401580931b2615c41b48381116e075c0a083c68327002c03b817981de03b406784e880ef33840ae81f5040607fc02d8d7b02f202fc2e18caf0d5a0624251822d04a609b4144829d0c8601dc0d18c7506a6064a144c179017e07fc0fa85c30312128c116825301be002c0a484e883270fec0c9426d82f202fc0ff81f50b860624251822d0eca190435b829c84a701b453684ef04a505e66578ce10bfe05e212fc579046208dc5a74193956a2d445b68b71037217ac4b6895310d6316c3308ccd089e24e43bb896080ab015404982a682f307d40ff8ce10d5a0d4c1478d7b00f615e44a5826d0d5232ec12f836882bb080c04d8157829632ba0a7c227045d02a614e81790c222532005c069029e02a40058193151e05f41a140a9801604c426f400b80b6053c6d88a8f06b20d046c7815700d20b941748a9f15162a645448a8d082a187c144800b115228dc05489b482af07fc19d414f8d5a053c63781810639053e1ac864502ae106420f80cf08ae053c325815d1b5a19e42948390827b1914325863f02ae19241718419083e115c067813d094a24ac55143598c9618fc1ac8d970b050d66325863f0697021c2c3434395220e3c54e434180d2328c1018a9d0df22a3c1c783a5152205f454c433b85c637b218bc423062d0aae1b0849b093206e466b422585ca05240aa8101007105e614b8179044a0be40d0853c854b0aac19d89e913060a944ef433b8b820ac415e89d685af01a41a1410982120a0c0c182d70212040406782cd06760a6c3088c0b0bf50cee13d8283061f16fc4a642d7872e042616b816f02020c8c5d982d5059a15442ff8c971442042216bc16f064607642a88e1685ab04041b98296854f34c438d418586361092043c14b010e00a40c2408785aa16042bf84bf0306150c16b8641010e13841a0836508ce308419d40878306080c153818305aa150c16b80870afe0f241e1805108a2138a043c08706fa138a16bc581097e114c23183710a410b5625f802905aa001c18d8a87031a0e5c0ad42d58b16052e28b8d8502950a9e25f831a8493070421540eb81d60bea108c3631b0907e61ac8e0c83df01a400341df80d205f20e2cd09192502be0f580af116d052e0e2814a83af10dc21986390c8211641ff4141880232c40a041c98946127c1248dbc82a32ee45e0838d1769047608e88e100d2214c47683bb03f204760a8811c82eb10641b3416586be1b8c342870b1bf6028a0a8c06902ca23a433488ed02a2334a0b2c06902ca23b20a8c65b0542214c0b5815108e2124c39187210eb21cec0ba853711be16c4653862f0c0e34bc47388d704d617442208cfd11c613c447280e11afa34b20bac2a102ea18a20b2c16510a611c40a8816b0a760e4c318801702ea090447541758b62237a0b2c53b08e20544034885302d60a845018631042105461ef83e111d200a4429414b8382056a08ac16300c60452083c409087102ee5dd8cab03bd02c63198e10815b13242424069829e01a2035c121017501a6035834b02ea01a2044c49f095210a2034c0c9015a01a4187848680d705d40a5806b011232ba046c62f0be502260e2806b80d602b41a582d480d705d40a58151020e02b41a583190052121403581750162022425b808d03fe07d4670818903ae015424f80c106ba0d4c01481c905ae07ac153415186da0d2c6f341078696)) (q (ReplayFast.packedGroup 6 0x12e40428b990b2202842de408596ae0c041ad801f007733846f981b11b4e2c92015cb7515720c04374870d06b6336425c84f1003e035467c8b25010a27ac01d8b9908362e445c7802b1b1a2e042138d12810b08cc1188b9916ca372c6ed8512807717ac01d40458b522dd45c88bff010a0112050c5e9172102162f4875480130024180404b8142021c07780ed00d2066c12d82eb008e373c1418277036a02140678a650b8a372c5b883db14da012c65540858a6e0fec04581a7010a152449582d31c3e0e1a045c8bb10be223445588b90b62022a0dac087035337bc1a940a18336152c24280a10635066e034822082ff021c1b5406580c6019408e417b8b3e0194246416d80ea1252075c0eb1a25059623d81f107721ad209cc069042d04a61a68326820b19c42b240fb887e1252071c423093903565ca81b91571030603483b6816f299450789eb144e08645a740b188e60412053c19b03f9028e1c588bf04d208aa04fc54f0929025604a8b9705ce2e9204ac09516ea0e7c5bc40958736178203fc4b701c501c6138817c80d704a4035404586ae12e418a403b897a02dc3a886eb093631da019c4011bcd006e26c8b588003000403488810036096c1408033136d006e0008dc7136e271432b8069110205a4038801b137624dc01d807f09e2011417a86df0d4606f2022c071136e011449b407f803601c44d589b7126e26ec000826700fe37144e084f916b501fe2ff85d5181501c64e2807112e6006c4dd800100d2220403f89c10d4a23c408489b300d222040b589c505620f9c68e407f80d2220400d89bb07ce01c44b980010a2a34bc4db82bd17b610f46e285d9137d01c6000807102da2702038c0011b8e01a444089b700fe26c4038821b04ba26aa038c01b137626dc21e89bf1356024403888f0812305bc586407f8002371c4db809100fe2702048c09f000101fe000801b137601a4440807f11e204241518e4502fe10f44df407f935601c615b81e2808b099c4d5401b800211a400d893706d6010e1f880108037000414184dd0649000600d8001136d006e0348881003600ce1f080428037270c00081b7136d000602389c3003626dc0db89c1003626dc034888105e21b843a186e30e061a14019897302d2011419f89c307c6029c032853f02ca01c42a980a30aee129c03f807d000200f433d86810dee1bc418083b50762117c1ba404385b611c44e24033938a270429d806911020f8c0228007172d006e4e0804513861f643ed8069110205ac1f480b1126e13dc0da825b04e6227c4d889ab137e00cc4de89010c8e006a019c5cf05be13dc1f4816b0cb2155c10280fb03f637f4640801d0e821d1c01a86c50eb21c2c06a85f3088204e42d985ab0086112c293817b0ce6090c306401b84e60cb40d480e100360254019401b865236ec2ee84eb0182024400d41b593862704058893709ee01a444083e902d605dc4d5826b113e2c344df40b1938609f40bb8b0d137e10fc4e285c51c4e2e8a022c9c3137611144dd89c300d222040b581b5138201140e48937016209ac4d541c9938626ec13e806911020f9c6bd81c912e60b2465289ab138a26cc34588f0839313d403488810cb635ac392874307ce104c4e2404580d222044db81b7008906d64dd89c3008e26dc0da8069110226dc1f38d1f135501c6034888100e225ca0dbc269135506d64d582b9138906be4fa8de914e902ee07a82908017002c05d406b801601aa0d5c00b0355069e00584e88257002c095404f8016013a0d2c00b0671068e005844880e7002c039419d8016069a0cac00b035d00e600580388327002c0e541918016087a0b0c00b02c105fe1f48bda80a7002c02981e482cb05a42ab808302ca0bc2014c1eb005222d2058cb1509ea0f94058417d801605bc26b401383aa004a0bcc2c90ef105b628a840682bb026c294415998e624b2008c1b102ba1ab464a801102b22bcc6cb8ba90736147a0acc15d03621ab464a839d0a3d00460ae81b10d5a32540db8dcf165205640d8801082bb06c43568ab70312132c560839b157105661d4819c802300440c14153803607640c540e7837e07240c440a999c2166c63180a901ce176c34e40a98b3637846708ca3099e125c05441498446067c0a44151838232d20a7c069116d05260ed81d905ed04fe4a68229017e0344251816f195a062a00ac25f002904f604083d28017002c6f3813d0017002c5478a81073a2a52098c5eb0372134a008c069002104be0db848a825b10fc24841278ab20832046c62b0119047e213844680a3014419983808233134466740cd80d2000a057c01f03f102b600581b4812302445bd404b80d2012a050c545015901e618882fc80ef05b4034813e80eb05ac05040738c8e092a036c1431635016e1a5858880ab05bc15a4049850617fa023c047013634bc024850d0311013620c8ce2809334bc02386690b0e15846e384c50a41011e6978dcd1a9100be62f82f9034208b2016c4c5049100ae0dc837e8007077400180790006328c0978131024e047c0c584a30aa2060c637800b036a064403a8159009a033c076829f091e03842ff802f02821de4463825902a100565a48b7104662d42001c01103fe1de4016815d002a004400183970302080c00580ed01de121c02384fd063a00ac1b480af172e17845ba4047802a) (ReplayFast.packedGroup 6 0xadc133805505d90286001847b1249022e0458a77000624940198069118a01c4027409988e60222045ca77011629240388003124a01a44628779059234fc516408b8006249403488c514ee0afc32b808b0dc60bca045ca770e4e000c49280710e5102260b5823a810b03842664079858227d2038c06907c22312037c53103c229ac6df404d80060132036c4a903420212035c005033601a445b8087035203bc034800301da069c29b804704b6373c14183fb01160264100854880c30fc43418d1300de1a6202cc1770641015608d86e280a7014c4b7806910d2006c4a240538006236a028c2c90481013e23a807880930fa4330816900c21dbc15d82550dc6050c34781128067000c08e806910f2268c4bf801b858a006a018c6dd019e016200dc65500da3582004c43f186e32dc0964007876e0012001c01b0012001c06480cf02de01a465781890006373c670849f094200cc65280490062037c2c280e10bfe004419a40498036001c2e18033009232ec0048ca519c2373c0348003195e1ab41d385ff04c9012601980070312127c064816f0b0a0bfc0b080ff064500ce0b780c90012006c0348003000e373c0c484a101da00c43568745176201440c84031826604ac10382d100a5006e00480070192033c0b7810102120b34018801b01da00cc1428caf0312338424f81ab009200441a781731745012e294800480932b34027844c8067040400d8009059a001c0b780f904e60c3c14d403180120b3408080c902de0b440e9874f091e1844061401b800e373c00482cd00d2006c0018206803700240b781d90645004e6548764801700441a340098306001e0038099000e31bc06780130506171400380c901da002c0918d93006609f413b807102de006c1b4804f05aa07a4152800916e1006e00d824f0349006e2e2834512f6142a003c00b0192004c076806900e204ac1998031000e00a4002400b8026012c0058033019e05bc0348003026e081c0818c550035002e019801301da05bc03480ad1956015400580a70ad1002e04c803302de01a400980ed015a002c655827d0506033c0f482a50b8a00242ce8bf6806701a4064801300d60ccc0388dcb00630574002401b9bce1d12009c0cf0026006c2e28ca500e203240b7818b18de127c2518031026604841658de1130e2c340a0836d016e068c1a240319af6004a00dcdc70027006c0388031009203247008013194500c600d810900e2033c0b780490112378c66281c70d6e065200dc031019e01c40b78b0d0036379c1b4403182de2c3403480330142000c0548b59019e03240b780df09da01a401880fd032a0cf4009817b15c902a606480310152332a050c071038d00ce067898704b200cc00d807106d9006e05080cf02e2261c00d40a1867e033c038816f038e0c6405040a9866605f2050c33f161a0fd2038c07104fa32942a840718142033c0b78069015e01c41918511063a15440018007071202a41ea4071814203b40e18070815f028428c814b072e033c2e28069000a028c1d78b5e80e30324199807081530de423f40a1829600b6034802c812b0fa409e4093898a0542042c49f062501fe43d826110e101e61f9872902860f1439040738ab20e4a022c4711ca100fe2b18533079100ee56583170bfd00be1f4802f141627941308a56805f0f5c1cc402d916e0012013c1391b09007e3048219055e0a42004c2391b21001600484d1063a00242688189036200b400f8b25000a2e5c0138b9915722e442008419083e2e3c5c9858f0b761d2c3a686f30e6e04a45c0802f04222e52017c361091500b60138b99172217b42f48b57072e2e5200fc00909a2009c5cc8005172e2e446d28b570bda10c42ff8189031601ec119823716962d940ff8aed005a107c00f402d817e37c45688987027d00260138b9915722e445ba8bff15a600243788b950d020e5c5ab80af08622c92013c005004e2dd4015c02f0129009e0158b951aba2c941cb8b5719c206c45c880e3062e108c5a5833f06c6009a015c02b0df22dd2015cb9106220024200840500562e3a013c02b170208fc013401f87562e4a002c01f000a36141aa4005972200fc1cb8b571572021c00f802d164a372c5b2803b173208dc2f684cb000a2d2c6f28dcf00f6142412286b704c608a2002c1b30bda001200fcdcb16ca00ec5cc803f072e2d5c11b8b910bda007c28c807a800b08fc13786cb0d9a02cc33f80051c1900fe5c8803b17322e542f48dcb16ca00fc0498b56807f132c0c58d9715da07bc6e781b100762e646d28b251572135400e8d85008900ee5c88ca303de0c5c5ba803f172a00ec004403f9b2e328c0f783171bbe33846e58b6509960e5c0e0835516ae02a45928251169608fc11889ce807710145c7840f082e2e4a017c07903be144a015c5991815007e0f7858a80132ae45ba84f119b20c043748b4100562d2c05f800916ae33e4592801f1732328c67084cf0b36318c6f181e7029201cc109819f00fe0a1c0178b3d007e148c0e8401f860233e459286eb0e6e1bb438a835b097204c42f58b911702047c6894009817e2dd4278801f01ce2c9400884d5001208f46308045173100ae5ba8ab906020d6c00f802b16ae0214050803b173102865ba83010dd61cdc1ad823516ca372c5c885e9025e2c940df8cef0a25021618086ed0e62))) (q (q (ReplayFast.packedGroup 6 0x1a2c05040c18ab21ae43a3871d048e15ea050c1390009022601f806880ef022403b409980c60262044c18102a50036182808906ea003437b86750dd21a541f7831481130c1c374831507da0fac646407b8eae1d9c22e8575032d01de066820680eb03cc0508088809f179c05a824100f500ce019804983ce0232018c031027a255400188dd0182014c0578049126a1f0c3e2865f00ee124c68282a10b9601d435b804f1a9e24ea09ec053033601a629d802a807300e403440078072001a017c039005d000601c800080a700e40294033807200ca051c039014504b601c812c812700e404941078072041a097c039025d04ee01c814e827300e416b4029807200a2026c0390099030601c80c0826f00e416c41218072048207fc03901fd04d601c8a34826300e45224123807228ba08fc039143102f601c80bc823300e448d40f38072295a072c03914a5038601c89c6810f00e4043406f807201ba036c03900d901ae01c806a81bf00e450240d1807229e2065c03911e5032601c8a1a818b00e452740c38072296205dc03914f502c601c8a1c815b00e451b40a980722722053c03914fd009e066802702320186015806115e20e7c002409f8072263a046c039007e00ac002812d0a8204c2044c03f00550186030802a805b00e4016407b880601ea015c02b09a203346678af5000a0e845d2402b80562df201cc157007101861d18004800f001c14c405f87c2026a009c0df0025002632d80088053066c07940278052009a020c04102d901161ef804480b70b7c053404b87d2027c1e9401987d2006424a40478eb6050c044403f833600a401640118b621d743b8808d194d003e025805f0ebe02b409a80a900c2110c222843f0186032402d832d011e0044007832f02ea0392008c047015e06b401f8010811f05dc13e8b0c80c3061c023806d09ee02bc13e8b588097015c02f875f015a04d4054804b019211140c3827f09e20182025c0a9011e10fc02d80e1009605342be80d1079a0012030c03900d9012e054808f0886030c21f805b07f20384056813500ae0a8417786e30d1e033c4a6806105a6032c736804b06620f42047c0570152197402f875f015a04d42e782a1191617d408f8123019e02c202fc0ad026a0a84372805f05de015a02fc6d70d921a44056813501520a8432d808f059e0b2409b811f00c203b456389ed01762c9c0b3805f028a034c02d86310096030c02383f700da10cc09d831f01920ca406880c501620efa047c0ad026a02a40478b5904fa011c057806d09ee15445d0408f82ee1aec35386c9015a110c21f80c300b62c3413e8047015e01b427b8b3b037603540c68295011e064a09bc2c9023e086407641358152098408f4069920e24bc47f8159121900be034802e814701a4051407f80d201fa099c069069102c603480b0826301a4156412f80d20c22096c0690ad504ae0348dac818b01a4062412980d20f62091c0691cb5048603489a0823f01a444a411b80d22142089c06910c904360348874820b01a443e410380d221ea080c06910e103fe03488a481fb01a444b40f980d2229a077c06910e503b603488a881d701a445140e780d22152071c06910dd0356034888681a301a446040c980d222ea063c06910fd030e03488c8817b01a445740b780d22212059c06910ed02be034886c815b01a445040a980d2235204dc06910b9025e034885a812301a442c408b80d22182043c06911a101be034889c80db01a4469406b80d2220a030c06910c5016e03488cc80af01a4459404b80d2233a01fc4c50a3900ee16e80a88073026c014c029007205fa014c06b000a00e401f80288073021c01d803909fd00ee01c81830096344c01d404b80d6012c12b8087007206640378dcb00da1a6435480c70b4a132c17c852f1b7e055439e822e8097372c01c803b1a2631446cf82fb012e14c46df89e700ae158c02d808719ce01ac07080911bea0dbc1c14039810e01ac01c81c7010e339c2a181ef0a8a01ac0fb8d1309da03ac17d8105086900ee043808a807307bc2a1854500d601846f7815a800f001c077803b0df2001c07785ff06c601a40a6854d0792012a003c039000e00b201cc397007101360348528800f00e414180ad198a01a41b58683000d00e622a803b000602b42998363098601a40268039084600141c28528815b000c6f880ad0016108c20c85ff0986061405684230a9a17fc0348363072a012a056c2830d59001e0088006801702b4057800b0cca01ac6cd8582801700144848d9b015a0a0c13d806906d61a0c00580ad1212366c1b5841f0006034405e804d01de00e41e08134815f366c20e8d74815b366c20e85fe815303d40a340a78b9e1cb200bc535002d028629d8a5a811701ac0e3407981020eb2038c53b0a1d015621f804080a3159c33c402f805e2222027c3bd192d00060008dc700a90006001892500d22314000803300e201e40b28a76800329d402a89f50006249453b81af0b8a00043f680710d1628b2000c9f500aa05dc045805304d600041398b5e80030004001892513ea0b1402780550116014c50a8c73031e28b4164810d033a2cd2027ca7300aa000c4928069118a29dc0508071009e34fc4cb805114590286001892514ee27d40d780711465015653b80690116014c52480a1118a000c492816313ea) (ReplayFast.packedGroup 5 0xa44e5402b805200ac4dc80a90142000c13480db11e900ae0148031000623d4000802f02f226d407a802b0cb609f46bd82a1163500c6014804912e900ae06a8029805202dc050806b07be14ec65f800301cd00a600181390112032a000c02b000200fc014806901c100a60d88028800306c401580011b8e272a015c02b09ee00c403883df0cb200da018c03f006100ae03580030196018c32d83e1006900a66e38001800200bc0148267014100a6014802b07c200040f68003019500ae01f802b0a7600043308029025a00de001813d11e900d623980468053012403580e30052031c0f78031805614ec06a4029804e01ac01780d50a7600ac0148043068900be01f802b00a614ec49d401b814214640cd80270006371c018800104ce003409580b8802f04ec2628027007e000c00b812b05f9005e013804d002e00fc64f81f3007e000c01380930a7a00bc19b805906f2120c1ea40178a66000c026802700a20dec1bb812b002e0932008c16b020500360138c9e8017041c0154001801a01d40b581370016004400d80c3000211b421d802d018a0874042831f025204c424980831cba1c84318873b0006046410a80a0803701d4006816b0016004401f80ab180a1c94074800300d2247c52681250876291c016808514a1003603a816b00220034050803514aa039400d8393123218c40848045055e288a01ac075014200d4061801b0006046201ac07502d604bc09b800d0216124c3908b17007e000c034891f01ee045200bc32b0615003603a8137007e044c097809f019e11ac05080170036018c04c80c318ce050c4dc800d1a15005e0b5813708d6124c08c891f0a7602941c988ef0c623374006c2a10a3602d2005c00300160b1c2418b9e801700b401f8057001601a405e400b9576044c01a803702d6015c027800b067e0044001811900be1e9c24a804b0e461c840a2807d01061c4437f8915010a11ac48b853b0726343400b83b3076a18cc2a9855509e6026c006842e80af013c001891e809f002c09b801102260124087813f0186015c4c8809d0096050c58d82a10a36013a09fc0750273006c050409d826e030c02b89b9092a0fa4232400b9576004401f800300ea027423580630232247c29d8d0d189a13c4005836c81371b9c16186f30b5a175a03ac057011202f2008c0750272044c27b80110136000c48f846b0a7633da04dc0030135004632d812f0022015c09ec47300c6011a008c139022613dc09784750e521c9c050826b058a004209cc0bd00060464050801b0185027e024809f0055044e4aa800311b2028400d8112804b071424a40219b460084012842c81e7)) (q (ReplayFast.packedGroup 4 0x19fc6d4401184fa2cac5ac807f0141003e0478049133e1f3c4d287d1020a10fc040804100960b2c0324009800215640478007067e0b8432f8009001e01244cf87cf134a1f4408285cd087e02040b583e901f6012c01280190e3e073400e869700420a3406b8676801f28e44c480ed00aa28c2004c001000e15640048049079603ba004c00100922cac0478009023a033c2ce859f0c12197c2ac807302d60044080810d001e016c2d78d890e4e01ec02e400f8266040a004cb2b0cbe1564047816708ea0acc07a811705261a241f4812102663622003c001000e2cac050808f02f2371c001802902ce003c01580810012029c05680bb016203d410c826104f100260b38009026a034406480f5003e036401d86d4801311d40b385b1005e048c06f8261001100be2d88c7308f210fc08f402b810e01bc0368c7301fd003e0018dc702f205dc0148b2b1a2a193c0508779011e09f4015800f07be059c07980f901d603f41308d5a8057059c170808107d203043938685168a025408880f101a6051a014cb2b1a2a193c0508779011e09f401c802907d20f3c060893112521c9c07d4029801e022c0488c73012d001e001800100a61564003811b07962372003c00102ce014c2ac800702be014a003c393015d0006014802d0002001c01740298056) (q (ReplayFast.packedGroup 3 0xc3bd800b0001000e005800900060284066801b03de001400a830300c10016004800b0036024c05f8005002608a2002c0090016000c00d809303de001c05f8caf00ee037413880a30009001e005800680070024005801b0005002e1cb8009804e0db2003c0cd03de0032001c017000900060d881771a2a00042e48322800300fc003800b1b8e001c019800700120a1c047833f0002003c02480110006047423a8019020610fc05940198ab20204033807918ce2d1429c801d0e3e30d4093820b0046326437a803c80230a1c0008007067e0044040816b07d2125402580250032104438f85251932007461a86b1024e) (ReplayFast.packedGroup 0 0x8d005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17551 : (runProg 6 (evenMask 217) (s17551,get4 s17551 0) p17551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h68 h74 h76 h82 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4484,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1120 82),(R (R Z5585 u90 90) u126 126),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2136,Z7740,Z2136,Z2136⟩,(R Z3122 u108 108)⟩,⟨⟨(R u15 Z308 15),Z4806,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1439 76),(R (R Z6046 u24 24) u88 88),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2396 u102 102) u112 112),Z3359⟩,⟨⟨(R u79 Z647 79),(R Z5113 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6986,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2673,Z3675⟩,⟨⟨(R u82 Z903 82),(R Z5338 u90 90),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1920 u102 102),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2896,Z3980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1260,Z5656,Z1260,Z1260⟩,⟨(R u74 Z2181 74),Z7764,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3197⟩,⟨⟨(R Z376 u24 24),(R Z4837 u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1500,(R (R Z6400 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2526 113),Z3506⟩,⟨⟨(R u74 Z703 74),Z5154,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1770,(R (R Z7309 u24 24) u88 88),Z1770,Z1770⟩,Z2697,Z3759⟩,⟨⟨Z952,Z5415,Z952,Z952⟩,⟨(R u38 Z1939 38),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u113 Z2955 113),(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4676,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1362,Z5715,Z1362,Z1362⟩,⟨(R u48 Z2253 48),(R Z7831 u104 104),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4882 u126 126),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1517,(R (R (R Z6804 u24 24) u68 68) u88 88),Z1517,Z1517⟩,(R u113 Z2569 113),Z3566⟩,⟨⟨(R u15 Z731 15),(R Z5225 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1819,(R (R Z7407 u24 24) u88 88),Z1819,Z1819⟩,(R u38 Z2773 38),Z3828⟩,⟨⟨(R u82 Z1000 82),Z5491,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2016,Z7639,Z2016,Z2016⟩,(R Z3012 u126 126),Z4216⟩⟩,⟨⟨⟨Z261,Z4766,Z261,Z261⟩,⟨Z1398,Z5771,Z1398,Z1398⟩,(R u48 Z2351 48),(R u63 Z3273 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5077,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6929,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2623 113),Z3617⟩,⟨⟨(R u79 Z757 79),Z5290,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1838,(R (R Z7512 u24 24) u88 88),Z1838,Z1838⟩,(R u127 Z2837 127),Z3866⟩,⟨⟨(R Z1072 u81 81),(R Z5532 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z7705 u104 104),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,(R u127 Z3061 127),(R Z4380 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4504,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,Z5601,Z1129,Z1129⟩,⟨Z2141,(R Z7748 u104 104),Z2141,Z2141⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z331 79),(R Z4813 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,(R (R Z6294 u24 24) u88 88),Z1452,Z1452⟩,(R u127 (R u79 Z2446 79) 127),Z3451⟩,⟨⟨(R u79 Z658 79),Z5127,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6999,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2682,Z3684⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R Z5362 u126 126),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 Z1927 38),(R (R Z7542 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R (R Z2910 u88 88) u104 104),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4584,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5669,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2191,(R (R Z7777 u104 104) u108 108),Z2191,Z2191⟩,Z3203⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4848 u126 126),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1504,(R Z6715 u68 68),Z1504,Z1504⟩,(R u113 Z2531 113),Z3517⟩,⟨⟨(R u74 Z709 74),(R Z5182 u126 126),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1796,(R (R Z7318 u24 24) u88 88),Z1796,Z1796⟩,(R u49 Z2719 49),Z3763⟩,⟨⟨(R Z965 u81 81),(R Z5420 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1943 38),(R (R Z7564 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2965,Z4148⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4708 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1369,Z5735,Z1369,Z1369⟩,⟨Z2295,Z7839,Z2295,Z2295⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R Z4888 u126 126),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1528,(R (R Z6841 u68 68) u104 104),Z1528,Z1528⟩,(R u113 Z2573 113),Z3579⟩,⟨⟨(R u79 Z742 79),(R (R Z5234 u90 90) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1824,(R (R Z7490 u24 24) u88 88),Z1824,Z1824⟩,(R Z2801 u126 126),Z3832⟩,⟨⟨Z1023,(R Z5507 u126 126),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z7650,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3017 u90 90) u126 126),(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z275,Z4781,Z275,Z275⟩,⟨Z1407,Z5786,Z1407,Z1407⟩,Z2358,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z556 79),Z5085,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2634 113),Z3632⟩,⟨⟨(R u15 Z766 15),(R Z5297 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z7517 u24 24) u88 88) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u127 Z2847 127),Z3874⟩,⟨⟨Z1084,(R (R Z5541 u90 90) u126 126),Z1084,Z1084⟩,⟨(R u48 Z2050 48),(R (R Z7713 u104 104) u108 108),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3085,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1177 u88 88),Z5614,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2148,(R Z7752 u104 104),Z2148,Z2148⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z341 79),(R Z4823 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R (R Z6370 u24 24) u88 88),Z1470,Z1470⟩,(R u48 (R Z2477 u47 47) 48),Z3458⟩,⟨⟨Z680,(R Z5137 u126 126),Z680,Z680⟩,⟨Z1712,Z7014,Z1712,Z1712⟩,Z2689,Z3719⟩,⟨⟨Z925,(R Z5372 u126 126),Z925,Z925⟩,⟨(R u38 Z1931 38),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u49 Z2921 49),Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4640,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1289,(R Z5697 u126 126),Z1289,Z1289⟩,⟨(R Z2236 u108 108),(R (R Z7798 u104 104) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4857,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1509,(R Z6777 u68 68),Z1509,Z1509⟩,(R u113 Z2537 113),Z3524⟩,⟨⟨(R u74 Z715 74),(R Z5192 u126 126),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1801,Z7339,Z1801,Z1801⟩,(R u113 Z2733 113),Z3773⟩,⟨⟨Z970,Z5436,Z970,Z970⟩,⟨(R u38 Z1947 38),(R Z7581 u104 104),(R u38 Z1947 38),(R u38 Z1947 38)⟩,Z2978,Z4168⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4751,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z5742 u126 126),Z1388,Z1388⟩,⟨Z2329,(R Z7848 u108 108),Z2329,Z2329⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z4901,(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z6851 u68 68) u108 108),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,(R u113 (R u82 Z2577 82) 113),Z3589⟩,⟨⟨(R u79 Z746 79),Z5258,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1829,(R (R Z7501 u24 24) u88 88),Z1829,Z1829⟩,Z2806,Z3848⟩,⟨⟨Z1048,(R Z5514 u90 90),Z1048,Z1048⟩,⟨(R u38 Z2034 38),Z7683,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z3031 63),(R Z4311 u126 126)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4786,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1425,Z5841,Z1425,Z1425⟩,(R u48 (R u38 Z2362 38) 48),Z3320⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5095,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1629,(R (R Z6955 u24 24) u88 88),Z1629,Z1629⟩,Z2647,Z3641⟩,⟨⟨(R u79 Z786 79),(R Z5312 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),(R (R Z7521 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2855,Z3878⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R Z5563 u90 90),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2102,(R Z7724 u108 108),Z2102,Z2102⟩,Z3092,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4544,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z5640,Z1236,Z1236⟩,⟨(R u74 Z2171 74),Z7758,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3175 u126 126)⟩,⟨⟨Z353,Z4827,Z353,Z353⟩,⟨Z1495,(R (R Z6386 u24 24) u88 88),Z1495,Z1495⟩,(R u49 Z2511 49),Z3498⟩,⟨⟨Z695,Z5143,Z695,Z695⟩,⟨(R (R Z1760 u66 66) u102 102),Z7023,(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,Z2693,Z3735⟩,⟨⟨Z948,Z5401,Z948,Z948⟩,⟨(R u38 Z1935 38),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u113 Z2946 113),Z4044⟩⟩,⟨⟨⟨Z154,Z4656,Z154,Z154⟩,⟨(R (R Z1309 u10 10) u18 18),(R Z5707 u126 126),(R (R Z1309 u10 10) u18 18),(R (R Z1309 u10 10) u18 18)⟩,⟨Z2241,Z7817,Z2241,Z2241⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z426 1),Z4866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1513,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z1513,Z1513⟩,(R u49 Z2544 49),Z3542⟩,⟨⟨(R u15 Z726 15),Z5220,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R (R Z7400 u24 24) u88 88),Z1814,Z1814⟩,Z2755,Z3799⟩,⟨⟨Z990,(R Z5463 u126 126),Z990,Z990⟩,⟨Z1989,Z7635,Z1989,Z1989⟩,Z2984,(R Z4188 u126 126)⟩⟩,⟨⟨⟨Z244,Z4755,Z244,Z244⟩,⟨Z1393,(R Z5751 u126 126),Z1393,Z1393⟩,Z2345,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z531 15),Z5062,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z6866 u68 68) u104 104),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,(R u49 Z2608 49),Z3613⟩,⟨⟨(R u79 Z751 79),Z5274,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,(R (R (R Z7507 u24 24) u88 88) u108 108),Z1833,Z1833⟩,(R u63 Z2815 63),Z3860⟩,⟨⟨Z1057,(R Z5522 u90 90),Z1057,Z1057⟩,⟨(R u48 Z2039 48),Z7691,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3050 127),Z4341⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u102 102),Z4796,(R (R Z299 u66 66) u102 102),(R (R Z299 u66 66) u102 102)⟩,⟨Z1429,Z5860,Z1429,Z1429⟩,Z2367,Z3328⟩,⟨⟨(R u15 Z631 15),(R Z5104 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1654 u88 88),Z6978,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2666,Z3668⟩,⟨⟨(R u79 Z792 79),(R Z5329 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1912,(R (R Z7527 u24 24) u88 88),Z1912,Z1912⟩,(R Z2883 u24 24),Z3885⟩,⟨⟨Z1110,(R (R Z5571 u90 90) u126 126),Z1110,Z1110⟩,⟨Z2112,Z7731,Z2112,Z2112⟩,Z3112,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1121 82),(R (R Z5586 u90 90) u126 126),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2137,(R Z7741 u104 104),Z2137,Z2137⟩,(R Z3123 u108 108)⟩,⟨⟨(R u15 Z309 15),Z4810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1440 76),(R Z6076 u104 104),(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),Z3395⟩,⟨⟨(R u79 Z648 79),(R (R Z5114 u90 90) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6993,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2678,Z3677⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R Z5339 u90 90) u126 126),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨(R Z1922 u102 102),(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2907 u88 88),Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,Z5658,Z1273,Z1273⟩,⟨(R u74 Z2182 74),Z7765,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3198⟩,⟨⟨(R Z377 u24 24),Z4843,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1501,Z6518,Z1501,Z1501⟩,(R u113 Z2527 113),Z3510⟩,⟨⟨(R u74 Z704 74),(R Z5156 u126 126),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1772,(R (R Z7310 u24 24) u88 88),Z1772,Z1772⟩,Z2700,Z3760⟩,⟨⟨Z960,(R Z5416 u126 126),Z960,Z960⟩,⟨(R u38 Z1940 38),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u113 Z2956 113),Z4140⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1363,(R Z5716 u126 126),Z1363,Z1363⟩,⟨(R u48 Z2254 48),(R Z7833 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),Z4883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,(R Z6830 u68 68),Z1518,Z1518⟩,(R u113 Z2570 113),Z3572⟩,⟨⟨(R u15 Z732 15),(R Z5228 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,(R (R Z7409 u24 24) u88 88),Z1820,Z1820⟩,Z2783,Z3829⟩,⟨⟨Z1005,Z5492,Z1005,Z1005⟩,⟨(R Z2024 u104 104),Z7640,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3013 u90 90) u126 126),(R Z4249 u126 126)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4767 u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1401,Z5772,Z1401,Z1401⟩,(R u48 Z2352 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z550 79),Z5081,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2624 113),Z3618⟩,⟨⟨(R u15 Z760 15),Z5292,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1847,(R (R Z7514 u24 24) u88 88),Z1847,Z1847⟩,(R u127 Z2840 127),Z3868⟩,⟨⟨(R Z1074 u81 81),(R Z5535 u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u38 Z2046 38),Z7706,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3062 127),(R Z4384 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4508,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),Z5605,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,(R (R Z7749 u104 104) u108 108),Z2142,Z2142⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z334 79),(R Z4815 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R (R Z6350 u24 24) u88 88),Z1464,Z1464⟩,(R u127 (R u79 Z2447 79) 127),Z3452⟩,⟨⟨(R u79 Z659 79),Z5128,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7005,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2684,Z3686⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),Z5363,(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 Z1928 38),(R (R Z7544 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R Z2911 u88 88) u104 104),Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4588 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5671 u126 126),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2203,(R Z7778 u104 104),Z2203,Z2203⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4849,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1505,(R (R (R Z6717 u24 24) u68 68) u88 88),Z1505,Z1505⟩,(R u113 Z2532 113),Z3519⟩,⟨⟨(R u74 Z710 74),(R Z5186 u126 126),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1798,(R (R Z7319 u24 24) u88 88),Z1798,Z1798⟩,(R u113 Z2727 113),Z3764⟩,⟨⟨(R Z966 u81 81),(R Z5424 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z1944 38),(R (R Z7565 u24 24) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2969,Z4152⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,Z5736,Z1371,Z1371⟩,⟨Z2303,Z7842,Z2303,Z2303⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4892,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1529,(R (R Z6843 u68 68) u108 108),Z1529,Z1529⟩,(R u113 (R u82 Z2574 82) 113),Z3581⟩,⟨⟨(R u79 Z743 79),Z5236,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1825,(R (R (R Z7494 u24 24) u88 88) u104 104),Z1825,Z1825⟩,(R (R Z2803 u102 102) u126 126),Z3842⟩,⟨⟨Z1025,(R Z5508 u126 126),Z1025,Z1025⟩,⟨Z2029,(R (R Z7668 u104 104) u108 108),Z2029,Z2029⟩,Z3018,Z4272⟩⟩,⟨⟨⟨Z276,Z4782,Z276,Z276⟩,⟨Z1409,(R Z5788 u126 126),Z1409,Z1409⟩,(R u48 (R u38 Z2359 38) 48),(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u79 Z557 79),Z5086,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,(R (R Z6951 u24 24) u88 88),Z1606,Z1606⟩,(R u113 Z2635 113),Z3633⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5301,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z7518 u24 24) u88 88),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨Z1085,(R Z5544 u90 90),Z1085,Z1085⟩,⟨Z2089,(R Z7714 u104 104),Z2089,Z2089⟩,Z3086,(R Z4412 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1179 u88 88),Z5615,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2150,(R Z7754 u108 108),Z2150,Z2150⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z343 79),(R Z4824 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R (R Z6372 u24 24) u88 88),Z1471,Z1471⟩,(R u48 (R Z2478 u47 47) 48),Z3460⟩,⟨⟨(R Z692 u10 10),Z5138,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u38 Z1723 38),(R Z7016 u104 104),(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2690,Z3725⟩,⟨⟨Z926,(R Z5381 u126 126),Z926,Z926⟩,⟨(R u38 Z1932 38),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2932 49),Z4028⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4644,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1292,Z5700,Z1292,Z1292⟩,⟨(R Z2237 u108 108),(R Z7799 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4858 u126 126),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1510,(R (R (R Z6794 u24 24) u68 68) u88 88),Z1510,Z1510⟩,(R u113 (R Z2540 u81 81) 113),Z3525⟩,⟨⟨(R u74 Z716 74),Z5205,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1808,(R Z7346 u104 104),Z1808,Z1808⟩,(R u113 Z2743 113),Z3774⟩,⟨⟨Z978,Z5447,Z978,Z978⟩,⟨(R u38 Z1948 38),(R Z7617 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2980,Z4172⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4752,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,Z5744,Z1389,Z1389⟩,⟨Z2342,Z7851,Z2342,Z2342⟩,(R u63 Z3266 63)⟩,⟨⟨Z512,(R Z4902 u126 126),Z512,Z512⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6853 u68 68),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,(R u49 Z2597 49),Z3593⟩,⟨⟨(R u79 Z747 79),Z5266,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1830,(R (R Z7502 u24 24) u88 88),Z1830,Z1830⟩,(R u63 Z2808 63),Z3849⟩,⟨⟨Z1051,(R Z5518 u90 90),Z1051,Z1051⟩,⟨(R u48 Z2035 48),Z7688,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u63 Z3037 63),(R Z4312 u126 126)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4787,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u76 Z1426 76),Z5844,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u48 (R u38 Z2363 38) 48),Z3325⟩,⟨⟨Z618,Z5099,Z618,Z618⟩,⟨(R Z1630 u24 24),(R (R Z6956 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2660,Z3642⟩,⟨⟨(R u79 Z787 79),Z5320,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1874 38),(R (R Z7523 u24 24) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z2859,Z3879⟩,⟨⟨(R u82 Z1107 82),(R Z5564 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2107,(R Z7726 u108 108),Z2107,Z2107⟩,Z3093,Z4432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4548,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1238,Z5650,Z1238,Z1238⟩,⟨(R u74 Z2172 74),(R Z7759 u108 108),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3194⟩,⟨⟨Z360,Z4832,Z360,Z360⟩,⟨Z1496,(R (R Z6388 u24 24) u88 88),Z1496,Z1496⟩,(R u49 Z2515 49),Z3500⟩,⟨⟨(R Z696 u10 10),Z5145,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R Z1761 u66 66) u102 102),Z7032,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,Z2694,Z3739⟩,⟨⟨Z949,(R Z5402 u126 126),Z949,Z949⟩,⟨(R u38 Z1936 38),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u113 Z2947 113),(R Z4048 u126 126)⟩⟩,⟨⟨⟨Z160,Z4664,Z160,Z160⟩,⟨(R Z1311 u10 10),Z5709,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u48 Z2243 48),(R (R Z7824 u104 104) u108 108),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4867 u126 126),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1514,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z1514,Z1514⟩,(R u49 Z2546 49),Z3543⟩,⟨⟨(R u15 Z727 15),(R Z5221 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R (R Z7403 u24 24) u88 88),Z1815,Z1815⟩,(R u38 Z2767 38),Z3823⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z5466,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1999 u47 47),(R Z7636 u104 104),(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z2986,(R Z4200 u90 90)⟩⟩,⟨⟨⟨Z247,Z4756,Z247,Z247⟩,⟨Z1394,(R Z5752 u126 126),Z1394,Z1394⟩,Z2347,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5070,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6881 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2610 49),Z3614⟩,⟨⟨(R u79 Z752 79),Z5275,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1834,(R (R Z7509 u24 24) u88 88),Z1834,Z1834⟩,(R u63 Z2820 63),Z3861⟩,⟨⟨Z1058,(R Z5525 u90 90),Z1058,Z1058⟩,⟨Z2040,Z7693,Z2040,Z2040⟩,(R u127 Z3051 127),Z4343⟩⟩,⟨⟨⟨Z300,Z4797,Z300,Z300⟩,⟨(R u76 Z1430 76),(R Z5861 u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u38 Z2368 38),Z3351⟩,⟨⟨(R u15 Z634 15),(R Z5105 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),Z6979,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2667,Z3670⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5330 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R Z7528 u24 24) u88 88),Z1913,Z1913⟩,(R Z2884 u24 24),Z3886⟩,⟨⟨Z1111,(R Z5575 u90 90),Z1111,Z1111⟩,⟨Z2116,(R Z7734 u104 104),Z2116,Z2116⟩,(R Z3118 u108 108),Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4492,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1122,Z5595,Z1122,Z1122⟩,⟨Z2138,Z7744,Z2138,Z2138⟩,Z3124⟩,⟨⟨(R u15 Z320 15),Z4811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1442 u90 90),Z6096,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),Z3397⟩,⟨⟨(R u79 Z656 79),Z5116,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6994 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2679,Z3680⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5352,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1925 38),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R (R Z2908 u88 88) u104 104),Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1274,(R Z5662 u126 126),Z1274,Z1274⟩,⟨(R Z2183 u108 108),Z7768,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3200⟩,⟨⟨(R Z378 u24 24),Z4846,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1502,(R Z6638 u104 104),Z1502,Z1502⟩,(R u113 Z2528 113),Z3514⟩,⟨⟨Z706,Z5175,Z706,Z706⟩,⟨Z1788,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1788,Z1788⟩,(R u49 Z2707 49),Z3761⟩,⟨⟨Z961,(R Z5417 u126 126),Z961,Z961⟩,⟨(R u38 Z1941 38),(R (R Z7562 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u113 Z2958 113),Z4144⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4692 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,Z5729,Z1364,Z1364⟩,⟨(R u48 Z2259 48),(R Z7835 u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z449 65),Z4886,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,(R (R Z6832 u68 68) u104 104),Z1519,Z1519⟩,(R u113 (R u82 Z2571 82) 113),Z3575⟩,⟨⟨(R u15 Z735 15),(R Z5232 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R (R Z7410 u24 24) u88 88),Z1821,Z1821⟩,Z2792,Z3830⟩,⟨⟨(R u82 Z1011 82),(R Z5493 u126 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2025 u104 104),Z7642,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3014 u90 90) u126 126),(R Z4251 u126 126)⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4773,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1403,(R Z5773 u126 126),Z1403,Z1403⟩,(R u38 Z2353 38),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z551 79),Z5082,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2632 113),Z3619⟩,⟨⟨(R u15 Z761 15),Z5295,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z7515 u24 24) u88 88) u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u127 Z2841 127),Z3871⟩,⟨⟨(R Z1075 u81 81),(R Z5539 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u48 Z2047 48),Z7708,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u127 Z3063 127),(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4512 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),Z5606,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,(R Z7750 u104 104),Z2144,Z2144⟩,Z3149⟩,⟨⟨(R u79 Z335 79),(R Z4816 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1467,(R (R Z6358 u24 24) u88 88),Z1467,Z1467⟩,(R u48 (R Z2475 u47 47) 48),Z3454⟩,⟨⟨(R u79 Z660 79),Z5135,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7009 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2685,Z3697⟩,⟨⟨Z917,Z5366,Z917,Z917⟩,⟨(R u38 Z1929 38),(R (R Z7545 u24 24) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u49 Z2914 49),Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4624,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5690,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2214 u47 47),(R Z7779 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4851,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1506,(R Z6719 u68 68),Z1506,Z1506⟩,(R u113 Z2534 113),Z3521⟩,⟨⟨Z712,Z5190,Z712,Z712⟩,⟨Z1799,Z7333,Z1799,Z1799⟩,(R u113 Z2731 113),Z3765⟩,⟨⟨(R Z967 u81 81),(R Z5429 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1945 38),Z7567,(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z2971,Z4160⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4728 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R Z5737 u126 126),Z1376,Z1376⟩,⟨(R Z2316 u47 47),(R Z7844 u108 108),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u74 Z492 74),(R Z4893 u126 126),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1534,(R Z6845 u68 68),Z1534,Z1534⟩,(R u113 Z2575 113),Z3586⟩,⟨⟨(R u79 Z744 79),Z5245,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,(R (R (R Z7496 u24 24) u88 88) u108 108),Z1827,Z1827⟩,(R (R Z2804 u102 102) u126 126),Z3843⟩,⟨⟨Z1037,(R Z5510 u90 90),Z1037,Z1037⟩,⟨(R u48 (R u38 Z2032 38) 48),(R Z7670 u104 104),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,(R u63 Z3024 63),Z4284⟩⟩,⟨⟨⟨Z281,(R Z4783 u126 126),Z281,Z281⟩,⟨Z1412,Z5835,Z1412,Z1412⟩,(R u48 Z2360 48),Z3317⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z5087 u126 126),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R Z1627 u24 24),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2636 113),Z3637⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5310,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z7519 u24 24) u88 88),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,(R u127 Z2850 127),Z3876⟩,⟨⟨Z1086,(R Z5549 u90 90),Z1086,Z1086⟩,⟨Z2090,(R Z7715 u104 104),Z2090,Z2090⟩,Z3087,(R Z4416 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4532,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),Z5635,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z7755,Z2153,Z2153⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4825 u90 90) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1481,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1481,Z1481⟩,(R u48 (R Z2479 u47 47) 48),Z3465⟩,⟨⟨(R Z693 u10 10),Z5140,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1736,(R (R Z7017 u104 104) u108 108),Z1736,Z1736⟩,Z2691,Z3729⟩,⟨⟨Z940,Z5397,Z940,Z940⟩,⟨(R u38 Z1933 38),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u113 Z2940 113),Z4032⟩⟩,⟨⟨⟨Z147,(R Z4648 u126 126),Z147,Z147⟩,⟨Z1295,Z5705,Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R Z7801 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u1 Z421 1),Z4860,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1511,(R (R (R Z6795 u24 24) u68 68) u88 88),Z1511,Z1511⟩,(R u49 Z2542 49),Z3533⟩,⟨⟨Z717,(R Z5207 u126 126),Z717,Z717⟩,⟨Z1812,Z7352,Z1812,Z1812⟩,(R u113 Z2745 113),Z3793⟩,⟨⟨Z979,(R Z5453 u126 126),Z979,Z979⟩,⟨(R u38 Z1950 38),Z7633,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2981,Z4180⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4753,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,(R Z5746 u126 126),Z1390,Z1390⟩,Z2343,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z524 15),(R Z4903 u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1550 u126 126),(R Z6861 u68 68),(R Z1550 u126 126),(R Z1550 u126 126)⟩,(R u49 Z2598 49),Z3595⟩,⟨⟨(R u79 Z748 79),(R Z5267 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1831,(R (R Z7504 u24 24) u88 88),Z1831,Z1831⟩,(R u63 Z2811 63),Z3854⟩,⟨⟨Z1052,(R Z5519 u90 90),Z1052,Z1052⟩,⟨Z2036,Z7689,Z2036,Z2036⟩,(R u127 Z3045 127),Z4328⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4792,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1427,Z5850,Z1427,Z1427⟩,(R u48 Z2364 48),Z3326⟩,⟨⟨(R u15 Z621 15),(R Z5101 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R (R Z6957 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2664,Z3649⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5326 u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1897,(R (R (R Z7524 u24 24) u88 88) u104 104),Z1897,Z1897⟩,Z2871,Z3880⟩,⟨⟨(R u82 Z1108 82),(R Z5569 u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2109,Z7728,Z2109,Z2109⟩,Z3094,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4552 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1248,(R Z5651 u126 126),Z1248,Z1248⟩,⟨Z2179,(R Z7761 u108 108),Z2179,Z2179⟩,Z3195⟩,⟨⟨Z366,Z4835,Z366,Z366⟩,⟨Z1497,(R (R Z6394 u24 24) u88 88),Z1497,Z1497⟩,(R u49 Z2524 49),Z3501⟩,⟨⟨(R Z697 u10 10),Z5146,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1763 u66 66) u102 102),Z7036,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,Z2695,Z3756⟩,⟨⟨Z950,Z5406,Z950,Z950⟩,⟨(R u38 Z1937 38),(R (R Z7556 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u113 Z2952 113),Z4124⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4668,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,Z5712,Z1341,Z1341⟩,⟨(R u48 Z2247 48),(R (R Z7826 u104 104) u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4880,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1515,(R (R (R Z6802 u24 24) u68 68) u88 88),Z1515,Z1515⟩,(R u49 Z2549 49),Z3553⟩,⟨⟨(R u15 Z728 15),(R Z5222 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R (R (R Z7404 u24 24) u88 88) u104 104),Z1817,Z1817⟩,Z2768,Z3826⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z5481,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2001 u47 47),Z7637,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2989,Z4208⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4757,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1395,Z5765,Z1395,Z1395⟩,Z2348,(R u63 Z3271 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5072 u126 126),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6918 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2621 113),Z3615⟩,⟨⟨(R u79 Z754 79),(R Z5276 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1836,(R (R Z7510 u24 24) u88 88),Z1836,Z1836⟩,(R u63 Z2823 63),Z3863⟩,⟨⟨Z1063,(R Z5530 u90 90),Z1063,Z1063⟩,⟨(R u48 (R u38 Z2041 38) 48),Z7697,(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,(R u127 Z3056 127),(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4798 u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u76 Z1437 76),(R Z5868 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2381,Z3352⟩,⟨⟨(R u79 Z645 79),(R Z5108 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),Z6980,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2671,Z3671⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5333 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z7529 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2885 u24 24),Z3930⟩,⟨⟨Z1112,(R Z5579 u90 90),Z1112,Z1112⟩,⟨Z2133,(R Z7736 u108 108),Z2133,Z2133⟩,(R Z3120 u108 108),(R Z4468 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1126 u88 88),Z5598,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2139,Z7746,Z2139,Z2139⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z328 79),(R Z4812 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,(R (R Z6238 u24 24) u88 88),Z1447,Z1447⟩,(R u127 (R u79 Z2443 79) 127),Z3399⟩,⟨⟨(R u79 Z657 79),Z5124,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6997,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2681,Z3682⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z5356,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u38 Z1926 38),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R (R Z2909 u88 88) u104 104),(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4580,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1277,Z5665,Z1277,Z1277⟩,⟨Z2189,Z7774,Z2189,Z2189⟩,Z3201⟩,⟨⟨(R Z379 u24 24),Z4847,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1503,(R Z6648 u104 104),Z1503,Z1503⟩,(R u113 Z2530 113),Z3515⟩,⟨⟨(R u74 Z708 74),(R Z5177 u126 126),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1789,(R (R (R Z7315 u24 24) u88 88) u108 108),Z1789,Z1789⟩,(R u49 Z2717 49),Z3762⟩,⟨⟨(R Z964 u81 81),(R Z5418 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1942 38),(R (R Z7563 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z2961,Z4145⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4700,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1366,(R Z5731 u126 126),Z1366,Z1366⟩,⟨(R Z2266 u12 12),(R Z7836 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z452 65),Z4887,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1520,(R Z6839 u68 68),Z1520,Z1520⟩,(R u113 Z2572 113),Z3578⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5233 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1822,(R (R Z7489 u24 24) u88 88),Z1822,Z1822⟩,(R (R Z2800 u102 102) u126 126),Z3831⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z5506,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2027 u104 104),Z7648,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3016 u90 90) u126 126),(R Z4252 u126 126)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4776,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1405,Z5777,Z1405,Z1405⟩,(R u38 Z2356 38),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z555 79),Z5083,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6948 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2633 113),Z3620⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5296,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z7516 u24 24) u88 88),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,(R u127 Z2846 127),Z3873⟩,⟨⟨Z1076,(R Z5540 u90 90),Z1076,Z1076⟩,⟨(R u48 Z2048 48),Z7711,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3071,(R Z4396 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4516,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1176 u88 88),Z5610,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2147,(R Z7751 u104 104),Z2147,Z2147⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z340 79),(R Z4819 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1469,(R (R Z6362 u24 24) u88 88),Z1469,Z1469⟩,(R u48 (R Z2476 u47 47) 48),Z3456⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7012,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2687,Z3704⟩,⟨⟨Z922,Z5370,Z922,Z922⟩,⟨(R u38 Z1930 38),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u49 Z2920 49),Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4628,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5695,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2215 u47 47),(R Z7797 u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4856,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1507,(R Z6728 u68 68),Z1507,Z1507⟩,(R u113 Z2535 113),Z3522⟩,⟨⟨(R u74 Z714 74),(R Z5191 u126 126),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1800,Z7335,Z1800,Z1800⟩,(R u113 Z2732 113),Z3769⟩,⟨⟨(R Z969 u81 81),(R (R Z5430 u90 90) u126 126),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1946 38),(R Z7571 u104 104),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z2977,Z4164⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4732 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z5740,Z1382,Z1382⟩,⟨(R Z2319 u47 47),(R Z7845 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3264⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R Z4897 u126 126),(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1540,(R (R Z6849 u68 68) u104 104),Z1540,Z1540⟩,(R u113 (R u82 Z2576 82) 113),Z3587⟩,⟨⟨(R u79 Z745 79),Z5247,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,(R (R Z7500 u24 24) u88 88),Z1828,Z1828⟩,(R (R Z2805 u102 102) u126 126),Z3847⟩,⟨⟨Z1046,(R Z5511 u90 90),Z1046,Z1046⟩,⟨(R u38 Z2033 38),(R Z7672 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u63 Z3025 63),(R Z4309 u126 126)⟩⟩,⟨⟨⟨Z287,Z4784,Z287,Z287⟩,⟨(R Z1418 u12 12),(R Z5836 u126 126),(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R u48 Z2361 48),Z3318⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z5091,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1628 u24 24),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2645,Z3639⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5311 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,(R (R Z7520 u24 24) u88 88),Z1871,Z1871⟩,(R u127 Z2852 127),Z3877⟩,⟨⟨Z1096,(R (R Z5550 u90 90) u126 126),Z1096,Z1096⟩,⟨Z2093,(R Z7717 u104 104),Z2093,Z2093⟩,Z3091,(R (R Z4420 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,Z5636,Z1235,Z1235⟩,⟨Z2168,Z7757,Z2168,Z2168⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z346 79),Z4826,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1494,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1494,Z1494⟩,(R u49 Z2509 49),Z3467⟩,⟨⟨(R Z694 u10 10),Z5142,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1759 u102 102),(R Z7020 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2692,Z3733⟩,⟨⟨Z941,Z5400,Z941,Z941⟩,⟨(R u38 Z1934 38),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2943 113),Z4040⟩⟩,⟨⟨⟨Z153,Z4652,Z153,Z153⟩,⟨Z1301,(R Z5706 u126 126),Z1301,Z1301⟩,⟨(R Z2240 u108 108),Z7813,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z424 1),Z4865,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1512,(R (R (R Z6796 u24 24) u68 68) u88 88),Z1512,Z1512⟩,(R u49 Z2543 49),Z3536⟩,⟨⟨Z721,Z5215,Z721,Z721⟩,⟨Z1813,Z7395,Z1813,Z1813⟩,Z2753,Z3794⟩,⟨⟨Z980,Z5457,Z980,Z980⟩,⟨Z1978,Z7634,Z1978,Z1978⟩,Z2982,Z4184⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4754 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,Z5750,Z1392,Z1392⟩,Z2344,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z525 15),Z5057,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R (R Z6864 u68 68) u104 104) u108 108),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,(R u49 Z2606 49),Z3596⟩,⟨⟨(R u79 Z749 79),Z5270,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,(R (R (R Z7505 u24 24) u88 88) u104 104),Z1832,Z1832⟩,(R u63 Z2814 63),Z3858⟩,⟨⟨Z1053,(R Z5521 u90 90),Z1053,Z1053⟩,⟨(R u48 Z2038 48),(R Z7690 u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3049 127),Z4332⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4793,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u76 Z1428 76),(R Z5851 u126 126),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u38 Z2365 38),Z3327⟩,⟨⟨(R u15 Z622 15),(R Z5103 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1653 u88 88),Z6972,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2665,Z3661⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5328 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,(R (R (R Z7526 u24 24) u88 88) u108 108),Z1911,Z1911⟩,(R Z2882 u24 24),Z3881⟩,⟨⟨(R u82 Z1109 82),(R Z5570 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2110,Z7729,Z2110,Z2110⟩,Z3096,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1259,Z5653,Z1259,Z1259⟩,⟨(R u74 Z2180 74),(R Z7762 u108 108),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3196⟩,⟨⟨Z375,Z4836,Z375,Z375⟩,⟨Z1499,(R (R Z6398 u24 24) u88 88),Z1499,Z1499⟩,(R u113 Z2525 113),Z3505⟩,⟨⟨(R u74 Z702 74),(R Z5147 u126 126),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1765,(R (R Z7308 u24 24) u88 88),Z1765,Z1765⟩,Z2696,Z3758⟩,⟨⟨Z951,(R Z5407 u126 126),Z951,Z951⟩,⟨(R u38 Z1938 38),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u113 Z2953 113),Z4132⟩⟩,⟨⟨⟨Z194,(R Z4672 u126 126),Z194,Z194⟩,⟨Z1343,Z5714,Z1343,Z1343⟩,⟨(R u48 Z2248 48),(R Z7828 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4881,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1516,(R (R (R Z6803 u24 24) u68 68) u88 88),Z1516,Z1516⟩,(R u113 Z2568 113),Z3563⟩,⟨⟨(R u15 Z729 15),(R Z5224 u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1818,(R (R (R Z7406 u24 24) u88 88) u108 108),Z1818,Z1818⟩,(R u38 Z2769 38),Z3827⟩,⟨⟨(R u82 Z998 82),Z5488,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2002 u47 47),(R Z7638 u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2990,Z4212⟩⟩,⟨⟨⟨(R u38 Z260 38),Z4758,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1396,Z5768,Z1396,Z1396⟩,(R u48 (R u38 Z2350 38) 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5074 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6920,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2622 113),Z3616⟩,⟨⟨(R u79 Z755 79),Z5289,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1837,(R (R Z7511 u24 24) u88 88),Z1837,Z1837⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨(R Z1070 u81 81),(R (R Z5531 u90 90) u126 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u48 (R u38 Z2044 38) 48),Z7704,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,(R u127 Z3057 127),(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4803,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1438,(R Z5872 u126 126),Z1438,Z1438⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),Z3357⟩,⟨⟨(R u79 Z646 79),(R Z5112 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z6983,Z1659,Z1659⟩,Z2672,Z3672⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5337 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z7530 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2886,Z3934⟩,⟨⟨(R u82 Z1119 82),(R Z5584 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2134,Z7738,Z2134,Z2134⟩,(R Z3121 u108 108),Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17551 ok17551)
