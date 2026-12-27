import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s31940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895936393117712) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 1135012667535654952) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970752647314) (lf 12818137100) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410180968632) (lf 115458653700116) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731907719) (lf 13825761358) (lf 9731907719) (lf 9731907719)) (node (lf 31339772796951) (lf 864793387331960884) (lf 31339772796951) (lf 31339772796951)) (node (lf 1135028616763637916) (lf 13288333382) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034753) (lf 828753594659717158) (lf 8658034753) (lf 8658034753))) (node (node (lf 29139004465171) (lf 8265006115321614434320) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564847) (lf 8265042167208377647162) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1098953083654062088) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 7305739413381651562546) (lf 3359023) (lf 3359023))) (node (node (lf 14832378013) (lf 8043681221830785957916) (lf 14832378013) (lf 14832378013)) (node (lf 127556839309448) (lf 8265069198701746569292) (lf 127556839309448) (lf 127556839309448)) (node (lf 16577896691) (lf 909834881834975244) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 891820485607211076) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 13825065000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526963769417) (lf 122605479329812) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 990883183660941348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 42332338626565) (lf 16644595832) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653869361651925142) (lf 13690830900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 1900767) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195139) (lf 9002839861568947552294) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 117657408552976) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 8043699256020504772672) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 9002839845076273135624) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440955) (lf 9002902918560800620594) (lf 3440955) (lf 3440955))) (node (node (lf 1269911) (lf 136349911810076) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 9150666036628746534988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936103172250681444) (lf 1900556) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539297) (lf 1044956072983101508) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 1135030259721961512) (lf 1974417) (lf 1974417)) (node (lf 138003407855771) (lf 1004411579695415334) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 882806686598234148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706443) (lf 7895909104260166680592) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 1008923970718318644) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 882780298318807048) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 127554489614374) (lf 3440913) (lf 3440913))) (node (node (lf 101165808402568) (lf 900805692213231644) (lf 101165808402568) (lf 101165808402568)) (node (lf 47834058006599) (lf 138551351017536) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590604) (lf 1098953083654438920) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342661) (lf 107764488110136) (lf 3342661) (lf 3342661))) (node (node (lf 6510092321) (lf 102258474123304) (lf 6510092321) (lf 6510092321)) (node (lf 120960038027460) (lf 131956025983066) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147447) (lf 81369766330388) (lf 8121147447) (lf 8121147447)) (node (lf 3539313) (lf 15570911306) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355786375) (lf 1008911876090257472) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 9150503890549486485550) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718491165) (lf 1004418177570586674) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 1098987168514752548) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 95667175669776) (lf 1543675923) (lf 1543675923)) (node (lf 1581243) (lf 7600977392753112088630) (lf 1581243) (lf 1581243)) (node (lf 7852564549) (lf 891787497707962376) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 101162317971498) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 134148203511820) (lf 16040911055) (lf 16040911055)) (node (lf 3457359) (lf 120958627840056) (lf 3457359) (lf 3457359))) (node (node (lf 55528894308389) (lf 1116992771199516712) (lf 55528894308389) (lf 55528894308389)) (node (lf 8781650092016033906830) (lf 122604673400840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 7231925398996240449556) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3416479) (lf 14764834908) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 864780749122306076) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 963880277192015912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 1564684) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255266875) (lf 9932996628) (lf 8255266875) (lf 8255266875))) (node (node (lf 13490069641) (lf 1135020366734786638) (lf 13490069641) (lf 13490069641)) (node (lf 93696104730989123407855654) (lf 927847081589604404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 13556768842) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 1098969576328478758) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836931262867980292) (lf 109960827043856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11806492703664705568800) (lf 131953878499386) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 97865662087176) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 8117396152626348228658) (lf 3195187) (lf 3195187))) (node (node (lf 270351) (lf 112160655638556) (lf 270351) (lf 270351)) (node (lf 99740291179273090748661770) (lf 123158993305676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 127556502716428) (lf 16577880275) (lf 16577880275)) (node (lf 3539291) (lf 8117477227315245695044) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 105564055535668) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 14630469672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248956297288) (lf 122607894986788) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 68727329366109) (lf 101158828195876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9887797112474035109892) (lf 1117010366271782998) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558581) (lf 1080976068271767604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564941984) (lf 1826924) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 108862791794726) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 138548129792016) (lf 14429905047) (lf 14429905047)) (node (lf 11953832472922519257092) (lf 9298077853035035983936) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742763) (lf 108860778528776) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 120958225186866) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 131955220676686) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936101522781798452) (lf 15569977356) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3178861) (lf 909835983628353606) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (node (lf 30240126951443) (lf 1008901980485484590) (lf 30240126951443) (lf 30240126951443)) (node (lf 9224371956933029609626) (lf 122606687289382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 127555697311780) (lf 1056863) (lf 1056863))) (node (node (lf 7600842263877932630150) (lf 9297861653864642740240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136352328261814) (lf 7084387493895012302902) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 666607514057605128) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 9003001991155533185062) (lf 3178773) (lf 3178773))) (node (node (lf 3959660571) (lf 963856087935942684) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 9150566950839874437184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 81366276538380) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 9002893914660080746552) (lf 3293511) (lf 3293511))) (node (node (lf 1319057) (lf 113254932578344) (lf 1319057) (lf 1319057)) (node (lf 14765629636) (lf 136354475212896) (lf 14765629636) (lf 14765629636)) (node (lf 16712130791) (lf 6567788569145960087572) (lf 16712130791) (lf 16712130791)) (node (lf 3252619) (lf 1098989367538155594) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 1116998271643877440) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 119858445107246) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103322218715) (lf 14966784056) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 14764703780) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 9664102416) (lf 5570453523) (lf 5570453523)) (node (lf 1581213) (lf 9150503894947532996662) (lf 1581213) (lf 1581213)) (node (lf 15638241477) (lf 127552475922440) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 13556596778) (lf 3309861) (lf 3309861))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 117661166649416) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 1098969576328445964) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 1044950574619574328) (lf 3195219) (lf 3195219))) (node (node (lf 10773348927598900822020) (lf 918836583665713192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470512453668972421186) (lf 1004400582565707784) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554793) (lf 1044932980017348628) (lf 136905775554793) (lf 136905775554793)) (node (lf 3359103) (lf 16375513196) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 1008895937198424092) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 927853678659469352) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951430) (lf 134153237331980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 1044956069761875988) (lf 16980599019) (lf 16980599019))) (node (node (lf 2885787659) (lf 15033172003) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957911) (lf 1008911876090232884) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1564760) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 8117369124431514189862) (lf 17249018081) (lf 17249018081))) (node (node (lf 85771907383428) (lf 9150485859658302554128) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581217) (lf 7527172407557188288576) (lf 1581217) (lf 1581217)) (node (lf 132506789388489) (lf 801715507710803976) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506485) (lf 107764085456946) (lf 3506485) (lf 3506485))) (node (node (lf 188431) (lf 9298077833243826683932) (lf 188431) (lf 188431)) (node (lf 113813212455051) (lf 8265105227498765598796) (lf 113813212455051) (lf 113813212455051)) (node (lf 16309182643) (lf 108858899480588) (lf 16309182643) (lf 16309182643)) (node (lf 3277149) (lf 120959433146436) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1089541) (lf 1335348) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 16912449576) (lf 16040452239) (lf 16040452239)) (node (lf 104576584825608357357961242) (lf 778276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498824900700) (lf 828760191729549348) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3154255887) (lf 1117015863829921888) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 1080977167783411764) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 1099000918718709842) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 115459861659686) (lf 3211529) (lf 3211529))) (node (node (lf 10805747849) (lf 9150593946049359642640) (lf 10805747849) (lf 10805747849)) (node (lf 125907840344261) (lf 8855365002464456196160) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846250187) (lf 120955406614536) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 127555294920754) (lf 3506497) (lf 3506497))) (node (node (lf 1826959) (lf 9298275991627431346204) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 9150593980134220103758) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135043461982863588) (lf 15570141196) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3342701) (lf 13288439878) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1006706695) (lf 927847081589604387) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 8043645202929371578414) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 778282) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 13153894436) (lf 909407) (lf 909407))) (node (node (lf 10035172900632860393480) (lf 864770297587630096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11584834533905444192282) (lf 8043645207327418089526) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925283) (lf 7231790284410349322248) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 828760191729549354) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 7084333436405832597532) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 9150666030031676768320) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927727) (lf 9932275724) (lf 7449927727) (lf 7449927727)) (node (lf 3162443) (lf 891813888537444408) (lf 3162443) (lf 3162443))) (node (node (lf 15101075617) (lf 123151745187880) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339913230) (lf 138555109113976) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880247) (lf 1044926382947483668) (lf 16577880247) (lf 16577880247)) (node (lf 3449251) (lf 15570976850) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541129293831) (lf 1008916278633300040) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325255864357) (lf 138550143057966) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 1004411581708681284) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 15569977380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 7379517363785671557136) (lf 14161191059) (lf 14161191059)) (node (lf 138551351525532) (lf 136351656640566) (lf 138551351525532) (lf 138551351525532)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 1900586) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875817996) (lf 7896071240443822080028) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 128106595147973) (lf 136352864600136) (lf 128106595147973) (lf 128106595147973)) (node (lf 202318730371180) (lf 127555294609420) (lf 202318730371180) (lf 202318730371180)) (node (lf 3359063) (lf 1098979471933505592) (lf 3359063) (lf 3359063))) (node (node (lf 30239321546759) (lf 918839882200645672) (lf 30239321546759) (lf 30239321546759)) (node (lf 102158438020456222074355730) (lf 9127583752) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956283577) (lf 828743702544842772) (lf 141303956283577) (lf 141303956283577)) (node (lf 3539327) (lf 134148204101720) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 1335336) (lf 1204357) (lf 1204357)) (node (lf 1333096278779002888) (lf 1008918473160097832) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 9076798001593970114710) (lf 12819005460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 828753594659684388) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624369291) (lf 16107044899) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 13422362676) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695256) (lf 14764728412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17248821441) (lf 7231952430489609371686) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237139) (lf 8265060158517142978576) (lf 1237139) (lf 1237139)) (node (lf 614467) (lf 9150485886046581620800) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 101164197019656) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211577) (lf 9002893911361545863218) (lf 3211577) (lf 3211577))) (node (node (lf 1319063) (lf 117658213859356) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 9298140910026889052236) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528306159669) (lf 111057922768908) (lf 66528306159669) (lf 66528306159669)) (node (lf 3440993) (lf 945863681135755332) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 138549404860468) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 1008926169741606952) (lf 1433745) (lf 1433745)) (node (lf 121510733439131) (lf 15570821156) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 97862440861732) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956871) (lf 7084252365015470014480) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119913) (lf 15033172020) (lf 66524279119913) (lf 66524279119913)) (node (lf 942115) (lf 666607512983797768) (lf 942115) (lf 942115)) (node (lf 3244301) (lf 11140956198) (lf 3244301) (lf 3244301))) (node (node (lf 828750302433935496) (lf 85765396955164) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8412634141899923931268) (lf 119859653066816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 1044950571398348808) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 1099005864373551154) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 918829986595848232) (lf 4362346525) (lf 4362346525)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554908754148) (lf 828743699055018004) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441009) (lf 1098987168514900038) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (node (lf 837769598262853778) (lf 9298023799943902789678) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 1098986069003108388) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971768328) (lf 9664004112) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16845856947) (lf 7527172402059630149686) (lf 16845856947) (lf 16845856947)) (node (lf 1876069) (lf 9002677715489687502856) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 882806686598234154) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 10469408796) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 7896125307828606435400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 107756703219724) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 909828287046959160) (lf 3342667) (lf 3342667))) (node (node (lf 417827) (lf 900819985864507432) (lf 417827) (lf 417827)) (node (lf 1071978770998051014) (lf 9150666047623862812768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2039929) (lf 9932455956) (lf 2039929) (lf 2039929)) (node (lf 3219847) (lf 1900632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 13690830915) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716797751741530132) (lf 9298276001523035996206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103053652125) (lf 14966882372) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067553) (lf 1098999263142838308) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161240211) (lf 7379562399781945344016) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 8043645209526441345082) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 9002758780282980319240) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 134148203937834) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230805) (lf 9298023790048298139676) (lf 121506572230805) (lf 121506572230805)) (node (lf 127556839325892) (lf 9150593976835685220424) (lf 127556839325892) (lf 127556839325892)) (node (lf 1990771) (lf 127555697311756) (lf 1990771) (lf 1990771)) (node (lf 3211609) (lf 1099005864776204344) (lf 3211609) (lf 3211609))) (node (node (lf 88859811084653856798556166) (lf 981890277923356712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361344659) (lf 122604674187272) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445854497302812360888) (lf 108861583835156) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 918823943845543952) (lf 134155988795500) (lf 918823943845543952) (lf 918823943845543952)))))) (node (node (node (node (node (lf 90117) (lf 1080953530431176720) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 918844280247222312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8929206034056095482002) (lf 105015306240012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 9932832788) (lf 2056315) (lf 2056315))) (node (node (lf 13490004103) (lf 1008919577168183374) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508531) (lf 12482723892) (lf 65424767508531) (lf 65424767508531)) (node (lf 1135030266232406172) (lf 14966898758) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8657969249) (lf 909818389160345638) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243008891726479364) (lf 8855301925681393827856) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581121) (lf 112162668904506) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 6789203534629336137736) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 101167015591986) (lf 3457327) (lf 3457327))) (node (node (lf 14832345237) (lf 8265042150715703230492) (lf 14832345237) (lf 14832345237)) (node (lf 1663051) (lf 9150512914241415659596) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 13153894412) (lf 16846332147) (lf 16846332147)) (node (lf 3440987) (lf 9002902928456405270596) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1008919572671741992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1549291054346977352) (lf 1099000914557960212) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2072701) (lf 91266713174052) (lf 2072701) (lf 2072701))) (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 963882476215304244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668572) (lf 884799) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227907) (lf 107763280150566) (lf 3227907) (lf 3227907))) (node (node (lf 14429642899) (lf 123154966773776) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 111062620389426) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 138548935098396) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 9298239989218691383372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 112434676557187077582389300) (lf 884748) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3162467) (lf 990899677409542212) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 1116992774085738550) (lf 4630683653) (lf 4630683653)) (node (lf 131954281660560) (lf 1135039055815114792) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029675210) (lf 12819152934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 12348489764) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 8264843985735028801552) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 1135024762163740724) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 9126903816) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 91266713583654) (lf 3457297) (lf 3457297))) (node (node (lf 101165808386184) (lf 918820090991149084) (lf 101165808386184) (lf 101165808386184)) (node (lf 56630687948871) (lf 8043744292016778559552) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314358860) (lf 9003001974662858768392) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162439) (lf 882806687940509752) (lf 3162439) (lf 3162439))) (node (node (lf 1319069) (lf 105557411659816) (lf 1319069) (lf 1319069)) (node (lf 13758972100) (lf 136354072559706) (lf 13758972100) (lf 13758972100)) (node (lf 7986798647) (lf 127553281228820) (lf 7986798647) (lf 7986798647)) (node (lf 3277173) (lf 13556875338) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208351879) (lf 1080969471201902627) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 113261375242286) (lf 31339638579237) (lf 31339638579237)) (node (lf 12839492374438441861196) (lf 122607492595762) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056415) (lf 13556596772) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 9150368766067990708240) (lf 3422724115) (lf 3422724115)) (node (lf 16980123835) (lf 112162400469046) (lf 16980123835) (lf 16980123835)) (node (lf 7852564517) (lf 9127100424) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1098979471933243434) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 7084387479601361141788) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 9298077857433082495048) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 828753594659684364) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 15570763832) (lf 3490127) (lf 3490127))) (node (node (lf 10773132748219717271556) (lf 1135007169977434152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728595) (lf 105012487553032) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466033208) (lf 7305712375291212873748) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 3441021) (lf 134155183489116) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548871) (lf 927831143905607708) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 1008916274136809512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215052822) (lf 778252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 134150351650836) (lf 8255135803) (lf 8255135803))) (node (node (lf 900799099506311300) (lf 14362632278) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855638) (lf 12885426228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 14966931530) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 6789203551122010554406) (lf 17249050865) (lf 17249050865))) (node (node (lf 1243022086335799300) (lf 7896107262643771342864) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1441222253865320480) (lf 136351925076026) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 132506789404873) (lf 801715506368626696) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326259) (lf 1044936280565547058) (lf 3326259) (lf 3326259))) (node (node (lf 778273) (lf 7896125283639350624284) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 131955086458956) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 107759387836428) (lf 16577880243) (lf 16577880243)) (node (lf 3178845) (lf 909834884116725828) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335443) (lf 105557613084724) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 15033172008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 122608834625572) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 344100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1171471) (lf 1135024764781297750) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 1135019264605519924) (lf 31339772813353) (lf 31339772813353)) (node (lf 140752589668512) (lf 16376127604) (lf 140752589668512) (lf 140752589668512)) (node (lf 3318163) (lf 891803991590617126) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 9298122862643030704144) (lf 10134659209) (lf 10134659209)) (node (lf 97926681079912863791333380) (lf 113262583201856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8255266891) (lf 9002902895471056437256) (lf 8255266891) (lf 8255266891)) (node (lf 3408193) (lf 15570714674) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 9150593952646429409308) (lf 1564823) (lf 1564823)) (node (lf 59928551710789) (lf 136353267253326) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250566708) (lf 127558113525772) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3244397) (lf 13288276038) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 900825489529700416) (lf 13221666949) (lf 13221666949)) (node (lf 63225610018867) (lf 100067235512366) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956382669815962) (lf 122606687453222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 101162317971492) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 79168327188496) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 666607514460258312) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 127554489778214) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 981870486713860124) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 9298140903429819285568) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 747678904554258444) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 108863999754296) (lf 3342663) (lf 3342663))) (node (node (lf 1581217) (lf 426024) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 138553498501216) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 7231871355800711905300) (lf 16712130775) (lf 16712130775)) (node (lf 3375481) (lf 990902975944425546) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13356032135) (lf 1135012670153392192) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 123156980039726) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709890977949) (lf 127556168122424) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 1900580) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 981863889644191760) (lf 10134659219) (lf 10134659219)) (node (lf 2072769) (lf 119858981978166) (lf 2072769) (lf 2072769)) (node (lf 16443547845) (lf 74774038741000) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 14093533226) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 7527136358968959959068) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477220814650114056) (lf 119860189937736) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317723713644) (lf 828760191729549324) (lf 202317723713644) (lf 202317723713644)) (node (lf 3227987) (lf 945857084065988664) (lf 3227987) (lf 3227987))) (node (node (lf 1368103) (lf 1008908577555300392) (lf 1368103) (lf 1368103)) (node (lf 12470404365078690807826) (lf 1004410478170505224) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554745) (lf 801722104780570644) (lf 136905775554745) (lf 136905775554745)) (node (lf 3383707) (lf 127557442404434) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055535656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 13690830888) (lf 31338833158153) (lf 31338833158153)) (node (lf 999917328870719638) (lf 122605478903828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 1099005862360285204) (lf 16980599003) (lf 16980599003))) (node (node (lf 5033271307) (lf 15033720928) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 1080969471201902644) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 778328) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 1044932981225308198) (lf 17249018049) (lf 17249018049))) (node (node (lf 3691175955) (lf 9298059812248247402512) (lf 3691175955) (lf 3691175955)) (node (lf 2105537) (lf 109964048269376) (lf 2105537) (lf 2105537)) (node (lf 136904835899593) (lf 9002812823478508863496) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 882803389405626418) (lf 3359031) (lf 3359031))) (node (node (lf 778255) (lf 113260167282716) (lf 778255) (lf 778255)) (node (lf 129207314784459) (lf 8855401037858544992332) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224480056519836713138) (lf 13556596748) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3318163) (lf 15570862148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 1597492) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 1008923970718318632) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 1826852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 882803388063301668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301739535) (lf 1135030262339436640) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 1135020364117164084) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 15570821208) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 11140792358) (lf 3293449) (lf 3293449))) (node (node (lf 12416458901) (lf 9298167898639304491024) (lf 12416458901) (lf 12416458901)) (node (lf 112713432342661) (lf 9150512907644345892928) (lf 112713432342661) (lf 112713432342661)) (node (lf 137454927306954) (lf 15570370568) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522881) (lf 1098976173398622258) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 95661001654312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 9150666037728258162766) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135043461982863588) (lf 134155988795404) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3285391) (lf 134153707094086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 927847087293972544) (lf 1543577607) (lf 1543577607)) (node (lf 102816619585683) (lf 8265006131814288850990) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 860288695843356722) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 107758045659172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224988445433233416) (lf 900799095143464976) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957909018) (lf 8265006136212335362102) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 81372987424776) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 11945787434) (lf 3473693) (lf 3473693))) (node (node (lf 12550643867) (lf 95667980976156) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 9298239982621621616704) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 127553281097740) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 9002902921859335503928) (lf 3244363) (lf 3244363))) (node (node (lf 303139) (lf 131948911951912) (lf 303139) (lf 303139)) (node (lf 131405532717255) (lf 8265123247394833252438) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 747678909252026388) (lf 16577781975) (lf 16577781975)) (node (lf 3473785) (lf 14093746258) (lf 3473785) (lf 3473785)))) (node (node (node (lf 22541129293829) (lf 1135017068199903304) (lf 22541129293829) (lf 22541129293829)) (node (lf 64325255864341) (lf 9150566940944269787182) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218701) (lf 13153894463) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105473) (lf 7248478244) (lf 2105473) (lf 2105473))) (node (node (lf 12013723795) (lf 7527091316375616405520) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 138550679928886) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 747672310840082440) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 884778) (lf 3424553) (lf 3424553))) (node (node (lf 10478164980977407000588) (lf 8043645193033766928412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194345) (lf 882806686598234124) (lf 16175194345) (lf 16175194345)) (node (lf 3424599) (lf 1044956072177795128) (lf 3424599) (lf 3424599))) (node (node (lf 56628540153895) (lf 927847081589604392) (lf 56628540153895) (lf 56628540153895)) (node (lf 133605361377491) (lf 14966390792) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641238713) (lf 107762072190996) (lf 136905641238713) (lf 136905641238713)) (node (lf 89619861766160) (lf 127558113656924) (lf 89619861766160) (lf 89619861766160))))) (node (node (node (node (lf 1335429) (lf 123156241842216) (lf 1335429) (lf 1335429)) (node (lf 32438747488267) (lf 1080976068271767592) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332287348809) (lf 9932890132) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250203) (lf 882796790993436708) (lf 16846250203) (lf 16846250203))) (node (node (lf 111061010333835) (lf 16107462768) (lf 111061010333835) (lf 111061010333835)) (node (lf 135801968418983) (lf 963880277192015924) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600517664) (lf 14967079004) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9482761497348356702400) (lf 101166210285606) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237127) (lf 9150503874056812068880) (lf 1237127) (lf 1237127)) (node (lf 680003) (lf 9298059838636526469184) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 828737104132898824) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277113) (lf 108863597101106) (lf 3277113) (lf 3277113))) (node (node (lf 1319055) (lf 119857237147676) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 8855446073854818779212) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329415221) (lf 14093533196) (lf 68727329415221) (lf 68727329415221)) (node (lf 3473761) (lf 9002956971651933814852) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 864791194952532022) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 1080983764853276712) (lf 1974447) (lf 1974447)) (node (lf 138003542139083) (lf 134155384815652) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050869) (lf 990889780730806308) (lf 17249050869) (lf 17249050869))) (node (node (lf 11745239183) (lf 7379400270195359711248) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023593) (lf 16107044916) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 74769206706184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 134151559610406) (lf 3293453) (lf 3293453))) (node (node (lf 87970997764232) (lf 819740897712603164) (lf 87970997764232) (lf 87970997764232)) (node (lf 1026930679425286276) (lf 123158187999296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314408036) (lf 9002956938666584981512) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 1098976173398786098) (lf 3227973) (lf 3227973))) (node (node (lf 6509830173) (lf 11677319208) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468941) (lf 136353804124246) (lf 59929625468941) (lf 59929625468941)) (node (lf 138555110105316) (lf 882786895388770324) (lf 138555110105316) (lf 138555110105316)) (node (lf 3457393) (lf 1099005865715728454) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 7527172397661583638574) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057741) (lf 12819251250) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 13288128548) (lf 2105567) (lf 2105567))) (node (node (lf 9731956873) (lf 1008885487810969616) (lf 9731956873) (lf 9731956873)) (node (lf 16845856923) (lf 109963377180726) (lf 16845856923) (lf 16845856923)) (node (lf 7852630117) (lf 801715503818375176) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 12348489770) (lf 3473695) (lf 3473695))) (node (node (lf 12550627467) (lf 1008892084880834588) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 8043699260418551283784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 294924) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 9002920936257845018680) (lf 3359055) (lf 3359055))) (node (node (lf 1368227) (lf 918834384642424872) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 9298240000213807661152) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393817) (lf 127553281277972) (lf 66528440393817) (lf 66528440393817)) (node (lf 3309947) (lf 884824) (lf 3309947) (lf 3309947)))) (node (node (node (lf 79791760605864921497911300) (lf 13691805772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11363716797751741415444) (lf 864791188308672564) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1135030266232520908) (lf 1004418178778546244) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067521) (lf 15570141220) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161436819) (lf 7527136352371890192400) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 8265006138411358617658) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 828737101985300488) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 1098999263142838314) (lf 3195179) (lf 3195179))) (node (node (lf 14832345243) (lf 7527172387765978988572) (lf 14832345243) (lf 14832345243)) (node (lf 110514207752328) (lf 9298167929425630068808) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679251) (lf 101162317971468) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 1098979471933669432) (lf 3277145) (lf 3277145))) (node (node (lf 88859811120682653817520134) (lf 1008911876090232872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1089990970954113218) (lf 1098983321566609416) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315284664) (lf 1044943975133790228) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 1116982327450206224) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 927851479636181032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1761367) (lf 107764957872140) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 120956211920916) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731907717) (lf 1080977171206242382) (lf 9731907717) (lf 9731907717)) (node (lf 65424767508503) (lf 900825483422728244) (lf 65424767508503) (lf 65424767508503)) (node (lf 794719) (lf 122608834773062) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 11140415526) (lf 8657969217) (lf 8657969217))) (node (node (lf 1243022086335799314) (lf 9150449830861283524624) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1441187619047669792) (lf 119859250413626) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15503777959) (lf 7231925392399170682888) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 7748461271151486107698) (lf 3506479) (lf 3506479))) (node (node (lf 990879889489084564) (lf 9150485866255372320796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 50033081294923) (lf 117661435084876) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662547) (lf 945863679390810124) (lf 16443662547) (lf 16443662547)) (node (lf 3473755) (lf 111063828348996) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 100066497314868) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 1135020364117164072) (lf 1433647) (lf 1433647)) (node (lf 1549304248956297302) (lf 122607492284452) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727732084845) (lf 1098969576328445988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9887580933094851559428) (lf 16913031292) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 981896874993221684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095008) (lf 1564780) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260675) (lf 1044942876830105638) (lf 3260675) (lf 3260675))) (node (node (lf 12282159239) (lf 131951059927056) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 8855355995265201438784) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1044942874816839688) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 115460666966066) (lf 3522875) (lf 3522875))) (node (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681396) (lf 16375513100) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3309923) (lf 127556503044164) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630814725) (lf 864793393975787578) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 927837185984856110) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 14966636582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 101160975794212) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 8855139796094808195088) (lf 13892706439) (lf 13892706439)) (node (lf 16711622839) (lf 1080987063388209204) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 127552475725832) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 1098969576328855590) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 927827290380107804) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 8265123235300205346880) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 127552476512264) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 1044942878038065208) (lf 3227975) (lf 3227975))) (node (node (lf 10805813393) (lf 109955995041832) (lf 10805813393) (lf 10805813393)) (node (lf 14765629642) (lf 138553095848026) (lf 14765629642) (lf 14765629642)) (node (lf 7986667575) (lf 81371108507668) (lf 7986667575) (lf 7986667575)) (node (lf 3309941) (lf 134153975529546) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355835527) (lf 1080969474624847936) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 9150512897748741242926) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839366271999406604316) (lf 1099000916571226162) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056383) (lf 14093533220) (lf 2056383) (lf 2056383))) (node (node (lf 5570207763) (lf 864770297587728400) (lf 5570207763) (lf 5570207763)) (node (lf 1532061) (lf 8265060179407863906358) (lf 1532061) (lf 1532061)) (node (lf 6778560549) (lf 74772696563720) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 13153894442) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 113263120072776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 11140382732) (lf 16040714415) (lf 16040714415)) (node (lf 3539279) (lf 12348915768) (lf 3539279) (lf 3539279))) (node (node (lf 10773348921001831055364) (lf 864793387331960872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 1004393985495842824) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259286072) (lf 97866467393556) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 3506557) (lf 1900652) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 10940022812) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 1117002666804314152) (lf 31338833174565) (lf 31338833174565)) (node (lf 103367511432038389123694614) (lf 115461539381260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114248065300118170422165562) (lf 127553281654804) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 963875879145439284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 14093639762) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 7231925408891845099558) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537312403) (lf 8043681215233716191248) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 138550948364346) (lf 1581241) (lf 1581241)) (node (lf 136904835915977) (lf 8117369107938839773192) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 828760195219259442) (lf 3391797) (lf 3391797))) (node (node (lf 221207) (lf 8043699236229295472668) (lf 221207) (lf 221207)) (node (lf 120410416455883) (lf 136353133035596) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315731) (lf 909835981346619404) (lf 16846315731) (lf 16846315731)) (node (lf 3195229) (lf 115461874925636) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1597587) (lf 109962102112308) (lf 1597587) (lf 1597587)) (node (lf 11745419407) (lf 16107044904) (lf 11745419407) (lf 11745419407)) (node (lf 67626206978123) (lf 516132) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 15569600548) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1140973579) (lf 1117012562409111619) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136309) (lf 13825065012) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 16375513183) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 1044943976341749798) (lf 3326211) (lf 3326211))) (node (node (lf 12416376981) (lf 9150566924451595370512) (lf 12416376981) (lf 12416376981)) (node (lf 11953940559313576148996) (lf 8043708263219759530048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 115457848393736) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 11946262578) (lf 3440961) (lf 3440961))) (node (node (lf 1826967) (lf 9298167905236374257692) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 138552290541646) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 120953527566348) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260781) (lf 120959567364166) (lf 3260781) (lf 3260781)))) (node (node (node (lf 107762072748165) (lf 918839888039215168) (lf 107762072748165) (lf 107762072748165)) (node (lf 32439150206995) (lf 102266258800686) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810525) (lf 1099000915765919782) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 1098979471933243428) (lf 1007727) (lf 1007727))) (node (node (lf 9346855575561) (lf 819734300642836496) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 7527136373262611120182) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 6567707497755597504520) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1099005863568244774) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 1008892084880736284) (lf 6107389979) (lf 6107389979)) (node (lf 127007486189767) (lf 8855446067257749012544) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 801722100888010764) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 891813887195267128) (lf 3424585) (lf 3424585))) (node (node (lf 1843361) (lf 117653515960360) (lf 1843361) (lf 1843361)) (node (lf 12322848423038629232654) (lf 136355548954736) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743)) (node (lf 3408249) (lf 14093582418) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7305658333200028598407) (lf 918844286085726280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 131953073193006) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766861) (lf 1098983324787834936) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 884772) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 1008885487811067920) (lf 10403094675) (lf 10403094675)) (node (lf 16980123805) (lf 123157516910646) (lf 16980123805) (lf 16980123805)) (node (lf 134155989721284) (lf 1098953083654012936) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162407) (lf 720938) (lf 3162407) (lf 3162407))) (node (node (lf 10477894764999764770828) (lf 7600923335263932383260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1477229061188665352) (lf 123158724870216) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1657395039200723052) (lf 11945787404) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277139) (lf 9002956965054864048184) (lf 3277139) (lf 3277139))) (node (node (lf 30239724216359) (lf 1080966172666970152) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512451469747699730) (lf 1004411577682149384) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775456441) (lf 101165002326036) (lf 136905775456441) (lf 136905775456441)) (node (lf 3408255) (lf 15570141272) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 109962102112296) (lf 1106053) (lf 1106053)) (node (lf 1333096278779019300) (lf 963882476215304232) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1108007568553951382) (lf 1004400583371014164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 1098959680724369428) (lf 16980598971) (lf 16980598971))) (node (node (lf 5033517067) (lf 15033172035) (lf 5033517067) (lf 5033517067)) (node (lf 101717107859607) (lf 1135012667535654964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1826904) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 801732000385220646) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838659603) (lf 112159850332176) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 8043681241621995257920) (lf 565315) (lf 565315)) (node (lf 136905372803273) (lf 7231952413996934955016) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 1044942877635412018) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614215221262) (lf 8043708243428550230044) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410282221707) (lf 9150548943038434689100) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007157) (lf 945866977925742604) (lf 2007157) (lf 2007157)) (node (lf 3375457) (lf 13154222148) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 117658683621428) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1117010363385823272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 122609640030244) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 891810587452260388) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301985295) (lf 1117024659922944112) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 14362001460) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 134155384815704) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 120957419880486) (lf 3326217) (lf 3326217))) (node (node (lf 12416360585) (lf 9150666003643397701648) (lf 12416360585) (lf 12416360585)) (node (lf 1026932878649893058) (lf 9298086860234290741312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930667) (lf 9127690248) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 1044956071775141938) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 819750793317302312) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 119861129461846) (lf 59929625468997) (lf 59929625468997)) (node (lf 138555110105330) (lf 747678904554389524) (lf 138555110105330) (lf 138555110105330)) (node (lf 3375473) (lf 1044950575559098438) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2617319431) (lf 927847081589628992) (lf 2617319431) (lf 2617319431)) (node (lf 133603213631667) (lf 8855301942174068244526) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605901) (lf 1004403883919212594) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 990899676335603748) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971784716) (lf 918813493921382416) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957843482) (lf 8855301946572114755638) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 1044916486537379848) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 127555294609450) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 9150368772665060474908) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 9298276011418640646208) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 97859890610188) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 111063023042616) (lf 3260747) (lf 3260747))) (node (node (lf 319523) (lf 138546787024936) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 9298167939321234718810) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 9002758786880050085908) (lf 16577781943) (lf 16577781943)) (node (lf 3539321) (lf 134154512400466) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 927853684363739212) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 9150593962542034059310) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890863261) (lf 13154902084) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067577) (lf 134148203937828) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 9150593966940080570422) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1044926382142177288) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 16375513130) (lf 3457321) (lf 3457321))) (node (node (lf 10478164982626875768844) (lf 8265006121918684200988) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 128106595147913) (lf 8265123239698251857992) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952553) (lf 909828284765110284) (lf 17248952553) (lf 17248952553)) (node (lf 3473751) (lf 9003002001051137835064) (lf 3473751) (lf 3473751))) (node (node (lf 30239724199943) (lf 12885426216) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410953375891) (lf 1004418174752014344) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956185273) (lf 1044942875622146068) (lf 141303956185273) (lf 141303956185273)) (node (lf 819744752043212816) (lf 1099005867192123484) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1597573) (lf 131952334995496) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1117004865827602472) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 66526963769431) (lf 14966489108) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 11140382756) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559947) (lf 16107044931) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 1008916274136809524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 1900735) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 828753596807315494) (lf 3162371) (lf 3162371))) (node (node (lf 1499287) (lf 113259361976336) (lf 1499287) (lf 1499287)) (node (lf 1614019) (lf 7600977398250670227520) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 1044936277746974728) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359035) (lf 891810588660383794) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 123155772080156) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 9150593979034708475980) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727597867061) (lf 720908) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 127556502880324) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 864791188510081078) (lf 2483134469) (lf 2483134469)) (node (lf 1581201) (lf 1080987063388209192) (lf 1581201) (lf 1581201)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050845) (lf 127555294609444) (lf 17249050845) (lf 17249050845))) (node (node (lf 13892722831) (lf 7600761199080276983824) (lf 13892722831) (lf 13892722831)) (node (lf 11511308769138242404404) (lf 16643981364) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1892581) (lf 801715503818178568) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 945847187119161382) (lf 3326221) (lf 3326221))) (node (node (lf 101165808402580) (lf 837755296490520604) (lf 101165808402580) (lf 101165808402580)) (node (lf 1026932878448541828) (lf 131954281152576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429734148749317144652) (lf 127552476348424) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260741) (lf 7305793459875714990136) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 1008901980485435432) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849541) (lf 138552827412566) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 891794094777729044) (lf 2023543) (lf 2023543)) (node (lf 3482023) (lf 13556711498) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 1008911876090232867) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 109962840309806) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555702301) (lf 11946156082) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 108857557303332) (lf 2105535) (lf 2105535))) (node (node (lf 87970662170760) (lf 1116971880478474256) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001260109979) (lf 8265042165009354391606) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 828737101985251336) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 101160975794218) (lf 3490079) (lf 3490079))) (node (node (lf 14698111115) (lf 7084369465202851627036) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 8265060189303468556360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 120952453365772) (lf 16040943823) (lf 16040943823)) (node (lf 3408207) (lf 115461069619256) (lf 3408207) (lf 3408207))) (node (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 9298276029010826690656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305946681) (lf 1098959680723828756) (lf 66528305946681) (lf 66528305946681)) (node (lf 3375485) (lf 16375513176) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152082650513412) (lf 1008918477656555596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 900819985864507444) (lf 1499191) (lf 1499191)) (node (lf 1008927827197264028) (lf 122608700555332) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034801) (lf 134155988795428) (lf 8658034801) (lf 8658034801))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 8855301948771138011194) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 9127149576) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 134155988795434) (lf 3309867) (lf 3309867))) (node (node (lf 10805813397) (lf 7600959364060951412764) (lf 10805813397) (lf 10805813397)) (node (lf 1044945627757707400) (lf 113263388508236) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 1098979471933243404) (lf 7852679219) (lf 7852679219)) (node (lf 3293529) (lf 7453376426261984362564) (lf 3293529) (lf 3293529))) (node (node (lf 88859811120685952352403462) (lf 1080969471201902632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981902380672499858) (lf 1099000913752653832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1121531563521933496) (lf 9002902902068126203924) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 13087408144))))) (node (node (node (node (node (lf 286725) (lf 89620667072540) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 13422362664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106587207) (lf 122608700391436) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 15570468884) (lf 8389615675) (lf 8389615675))) (node (node (lf 13490004101) (lf 1117005968225271886) (lf 13490004101) (lf 13490004101)) (node (lf 93694038668630720082395158) (lf 918839882200645684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 13557555274) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 127554489237542) (lf 8657838145) (lf 8657838145))) (node (node (lf 1243022085866012676) (lf 9298023783451228373008) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441222253865320504) (lf 123157785346106) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9076870068535266164902) (lf 7305712368694143107080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 828760193877082162) (lf 3162419) (lf 3162419))) (node (node (lf 270363) (lf 9298059818845317169180) (lf 270363) (lf 270363)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662515) (lf 990899676335603724) (lf 16443662515) (lf 16443662515)) (node (lf 3490139) (lf 7748542345840383574084) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 105557411659811) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 14362001448) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549304248486510664) (lf 105015708942372) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 70926889558125) (lf 97859890659364) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9887797105876965343236) (lf 1008923975214694486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 1008918473160097844) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 884831) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 9002893904764476096550) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 136349106503696) (lf 14429642887) (lf 14429642887)) (node (lf 11953940561512800755778) (lf 9150503900445091135552) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315742795) (lf 9002893888271801679880) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 11946098738) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 8265123215508996046876) (lf 1826971) (lf 1826971)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 13724918087124272316468) (lf 115455969345548) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342691) (lf 1099005865581510724) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10000343173) (lf 12483584058) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 11677368366) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675162) (lf 1004418176765280294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 990893079265738788) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 9150287701274697891856) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 1135030259721961524) (lf 16711688377) (lf 16711688377)) (node (lf 1925351) (lf 1098953083653816328) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 1044956070969835558) (lf 3522833) (lf 3522833))) (node (node (lf 1946378259) (lf 10469310492) (lf 1946378259) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 8855419045659984740416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211051) (lf 1099005861554978824) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 882806689282687032) (lf 3260743) (lf 3260743))) (node (node (lf 15100813469) (lf 112155286732840) (lf 15100813469) (lf 15100813469)) (node (lf 120960038027460) (lf 131956428636256) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130803) (lf 747678904822841364) (lf 16712130803) (lf 16712130803)) (node (lf 3342709) (lf 945866979670638666) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11208417415) (lf 1080969471201927232) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890977997) (lf 891817741928415288) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023663) (lf 720932) (lf 2023663) (lf 2023663))) (node (node (lf 5570256915) (lf 918813493921480720) (lf 5570256915) (lf 5570256915)) (node (lf 2072763) (lf 8855355989767643299894) (lf 2072763) (lf 2072763)) (node (lf 16443580645) (lf 990866690986508296) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 1098986069003108394) (lf 3260709) (lf 3260709))) (node (node (lf 51129237069837) (lf 102265050841116) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166964745) (lf 8043708267617806041160) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 127554489204748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 134152767569976) (lf 3162451) (lf 3162451))) (node (node (lf 88255274414891845003001860) (lf 900822184887795752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033618214931) (lf 860285394489851912) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710125068344) (lf 801722103438393364) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 3539325) (lf 16376463476) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 13087506460) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 1135017065582231592) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804116164807) (lf 14966161420) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 1098959680724205588) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812045835) (lf 14631329882) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957927) (lf 981890277923356724) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 14966997074) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 97867675353126) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537312389) (lf 8265042144118633463824) (lf 10537312389) (lf 10537312389)) (node (lf 17248559289) (lf 9150566947541339553850) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803301) (lf 1044932979212042248) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 7305793456577180106802) (lf 3424565) (lf 3424565))) (node (node (lf 221199) (lf 8265060165114212745244) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 138552156323916) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315699) (lf 13288128524) (lf 16846315699) (lf 16846315699)) (node (lf 3244381) (lf 13154058308) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7158066364012550996100) (lf 113260637044788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961290) (lf 1564708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025499227553884) (lf 134148203560996) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140973575) (lf 1080987066810892384) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558569) (lf 1008919572671742004) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 16376389748) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 891803992932794406) (lf 3178761) (lf 3178761))) (node (node (lf 12416376969) (lf 8855446040869469945872) (lf 12416376969) (lf 12416376969)) (node (lf 11953940561512599404548) (lf 8265069192104676802624) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 9127526408) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 134152364916786) (lf 3473729) (lf 3473729))) (node (node (lf 1564815) (lf 9150666010240467468316) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 8855446074954330406990) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104933028069) (lf 1098999263142838284) (lf 139104933028069) (lf 139104933028069)) (node (lf 3309933) (lf 15570878534) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1105927) (lf 918841539252813888) (lf 1105927) (lf 1105927)) (node (lf 63225878454323) (lf 105564793733166) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332555817037) (lf 1564714) (lf 53332555817037) (lf 53332555817037)) (node (lf 974959) (lf 891820483057057828) (lf 974959) (lf 974959))) (node (node (lf 18143082815497) (lf 837748699420753936) (lf 18143082815497) (lf 18143082815497)) (node (lf 67623924949035) (lf 105565330604086) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 6789068426640514777096) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 1098969576329019430) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 1134992876326158364) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 9150593972437638709312) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449927759) (lf 882786895388639244) (lf 7449927759) (lf 7449927759)) (node (lf 3457353) (lf 1044943977549709368) (lf 3457353) (lf 3457353))) (node (node (lf 15100813457) (lf 119852807651368) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339945998) (lf 138554572243056) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880279) (lf 747678907909849108) (lf 16577880279) (lf 16577880279)) (node (lf 3424633) (lf 120960372670546) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 136351119769646) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733389981) (lf 1099000916973879352) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 16375513124) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 7084369458605781860368) (lf 12013707411) (lf 12013707411)) (node (lf 2072733) (lf 131953610063926) (lf 2072733) (lf 2072733)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 14764703786) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875818004) (lf 105563585773596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1477229061188648968) (lf 131954818023496) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 202318730371182) (lf 990889780730806284) (lf 202318730371182) (lf 202318730371182)) (node (lf 3342675) (lf 127555697573944) (lf 3342675) (lf 3342675))) (node (node (lf 56628003282983) (lf 900825483422728232) (lf 56628003282983) (lf 56628003282983)) (node (lf 12470512453668770955282) (lf 12818907144) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283625) (lf 1044936278552281108) (lf 141303956283625) (lf 141303956283625)) (node (lf 3506559) (lf 134155988795480) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 113260637044776) (lf 1138821) (lf 1138821)) (node (lf 1333096278779019272) (lf 981896874993221672) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1108007568553853078) (lf 1004403881905946644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 801731996492808228) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 918844280247222324) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 14765514844) (lf 53332555800609) (lf 53332555800609)) (node (lf 17248952513) (lf 9002812839971183280166) (lf 17248952513) (lf 17248952513))) (node (node (lf 5838921751) (lf 7896125277042280857616) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 7305739390291907379208) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522871) (lf 882803390747803698) (lf 3522871) (lf 3522871))) (node (node (lf 1319067) (lf 8265069172313467502620) (lf 1319067) (lf 1319067)) (node (lf 129206375243915) (lf 8265123241897275113548) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727597867123) (lf 990902974870536204) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408225) (lf 134153572876356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 123156241842228) (lf 2483101701) (lf 2483101701)) (node (lf 1581231) (lf 1135024762163740712) (lf 1581231) (lf 1581231)) (node (lf 138003542139091) (lf 14965997604) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599005) (lf 11945787428) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731956875) (lf 702640709391581200) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 14630469684) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 134155989409908) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 15570616358) (lf 3178765) (lf 3178765))) (node (node (lf 12416458889) (lf 9298275985030361579536) (lf 12416458889) (lf 12416458889)) (node (lf 918844288368394372) (lf 117660629778496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68727060930661) (lf 134149546344456) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178821) (lf 127555295084594) (lf 3178821) (lf 3178821))) (node (node (lf 2214830097) (lf 864786790262095912) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 123159664394326) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355885498596) (lf 81366679322644) (lf 136355885498596) (lf 136355885498596)) (node (lf 3408241) (lf 127556637098054) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (node (lf 133603213598867) (lf 9150449847353957941294) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398229021) (lf 1004410480989077554) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 127556502716452) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971784712) (lf 927820693310341136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12550824091) (lf 9150449851752004452406) (lf 12550824091) (lf 12550824091)) (node (lf 8929278100447367282850) (lf 666607518889443336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1098976173398310954) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 864776894657495068) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 112163608428616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 101158828146700) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 909828285704781880) (lf 3293515) (lf 3293515))) (node (node (lf 352291) (lf 864791188308672552) (lf 352291) (lf 352291)) (node (lf 131405532684431) (lf 9150666044325327929434) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577650871) (lf 801722100888190996) (lf 16577650871) (lf 16577650871)) (node (lf 3187075) (lf 14764703832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 13691543628) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11363446580124630417428) (lf 9150666020136072118318) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 139103322218653) (lf 13154115652) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 127558113525796) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013756563) (lf 9150404794865009737744) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 105565599039546) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 747672312182259720) (lf 16577798375) (lf 16577798375)) (node (lf 3506473) (lf 15569977386) (lf 3506473) (lf 3506473))) (node (node (lf 10537361557) (lf 8855301932278463594524) (lf 10537361557) (lf 10537361557)) (node (lf 128106595131529) (lf 9298140907827865796680) (lf 128106595131529) (lf 128106595131529)) (node (lf 140753663541480) (lf 12348489740) (lf 140753663541480) (lf 140753663541480)) (node (lf 3178841) (lf 127555697737784) (lf 3178841) (lf 3178841))) (node (node (lf 88858040197222780681601030) (lf 963875879145439272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133605092909203) (lf 122604674023432) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284712) (lf 9002893894868871446548) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 864780748316999696) (lf 1098999263142969436) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (node (lf 10994736881380318601250) (lf 1135019264605519912) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 66526426882121) (lf 1004418175557320724) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 91265370996772) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559941) (lf 16644333688) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 927853678659469364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 1900639) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 828753598149492774) (lf 3187075) (lf 3187075))) (node (node (lf 1761431) (lf 9150512881256066826256) (lf 1761431) (lf 1761431)) (node (lf 1630403) (lf 112163071557696) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 828737105475076104) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391803) (lf 1044943977147056178) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 131951865233436) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 9298167931624653324364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528306044981) (lf 14764703756) (lf 66528306044981) (lf 66528306044981)) (node (lf 3514795) (lf 1098986069003272260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (node (lf 1974465) (lf 1117015860944044072) (lf 1974465) (lf 1974465)) (node (lf 138003407855819) (lf 1004410480183771174) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549853) (lf 97863783039012) (lf 16980549853) (lf 16980549853))) (node (node (lf 11745222795) (lf 85771570872336) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242388008) (lf 16912449588) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1925349) (lf 828737101985054728) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 945847188461338662) (lf 3375377) (lf 3375377))) (node (node (lf 101165137297544) (lf 864776894657396764) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408012) (lf 74774039166984) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293509) (lf 7453367412465659838520) (lf 3293509) (lf 3293509))) (node (node (lf 6509830161) (lf 100059182432296) (lf 6509830161) (lf 6509830161)) (node (lf 120960038027460) (lf 123159932829786) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147479) (lf 9932406804) (lf 8121147479) (lf 8121147479)) (node (lf 3506545) (lf 120959835799626) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208302727) (lf 1008911880586788928) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 112161863598126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 14966734898) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 127556636950564) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1134986279256391696) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 9150485880549023481910) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 882780298319003656) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 127555697311786) (lf 3522847) (lf 3522847))) (node (node (lf 14698373275) (lf 7379517370382741323804) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 8855355999663247949896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 15569551372) (lf 16040943791) (lf 16040943791)) (node (lf 3440975) (lf 12348751928) (lf 3440975) (lf 3440975))) (node (node (lf 29139809902597) (lf 1008906378532012072) (lf 29139809902597) (lf 29139809902597)) (node (lf 1071978770998018190) (lf 9298276037806919712880) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515448) (lf 6789203541226405904404) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3391869) (lf 15571058780) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205152083120300036) (lf 1080976071694614604) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772796967) (lf 12214255668) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 122608700719172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 134148204101668) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220629) (lf 8043645186436697161744) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 109963645616186) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 127552475971592) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 7231952437086679138354) (lf 3326251) (lf 3326251))) (node (node (lf 121506840682645) (lf 109961632350236) (lf 121506840682645) (lf 121506840682645)) (node (lf 127556839325832) (lf 7896134317226884448332) (lf 127556839325832) (lf 127556839325832)) (node (lf 7718199347) (lf 891820483057057804) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 108864805060676) (lf 3359067) (lf 3359067))) (node (node (lf 100617059360903) (lf 1116998268757737512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089988771729391762) (lf 105013292728332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315186360) (lf 111060607123476) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 963859940119330832))))))
set_option maxRecDepth 524288 in
private def p31940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11262478448894b123425244a3891a128a254c48d0951449e18f9126a2470b1489150f9864643e2821c491208541ae0ee906aa0a70bfc829454383b6150a8a1c04b2031450627385b2a27f401c10484fb06f944f6021832ca277139c28c9139899216ca379c7d10de5441608f910502751c563e88714a26f04d41c051358b4e0cb439f87c4a213038c88451338d9a1f12898c063224a081a897c50309f617e2896c1cd028144ae0ae9036a253017c035837c846719c411981b2a24f01ac282835ea24b030c05f802e865b0c54196512385fe173408e82a0a2431214343849ca23f444c2bb43ff86460ffa88ec11f220d446e0dc9119829205ba88bc15d016e06ca36bc1bb0f4205bc39a86d6a203070488044a1890a128219dc0490675445627d851ca227155c2aa84d6a2230bfc08e829ca21f1e643e7c7d10f9d443627d8518a217195c32f8640a2130c54021810721920cb21ffc59107fd441e24885d306a2105a882c491200e43ec2e98416a207073409e43ff81f60ffa880c4850d0e127483b830a894f12340e6868d094d1bfe2948091097608843d387270dfd0cf61de833ca1ff03c420050fda1ee43ee02f8208a1f3123c24883faa1ef140c27f867084a3076412850f5838604e2879c32301e20ffa878c32307fd1ace3c986b2a1df07240a050ed823a0a8a875c1db09f60812815c0b105ee153434190810ade1c068158700a1d302c411550e78cea16743164fb7a1ca362a6d6c1d7012208726ccc5630abe135a6cbc407084d362e0eb8091044512ae34a84aa9b033e741b28fb6875336041d48d87075636b21d4cd811b2e0ea46c54d97875e36066cc8d97076a3602872d0270d6d438e32f86550bfd438608f84149f470ec41d68fa2a1bf00fc86c50dd832e068409d50db83ae025411150d989ba0cba86bc3b909ba14a418a81d7012200fc11186f9065d1cfe3c9873ea1ab065c0d08140a1a703940208275208a434681e81068d9b1e4c36650cf8aea15cc33850cd83ba046c079820909920972865c63f0b6943263a086cf8e4e1b3a863c4c709921882803c505200d431633b86050a721154317856d0fbe1f843db50c38cf60c22860c4850d06127a85fc4df0a52075c04881e9044242f681386e08d9315f4071810704a21c1c36450bb8c1e1a2433841d18d32074285cc5ed0bea19c285bc235012e031c1d050b5812a0882383c7d70e0d074624681d1095542ce0e490b1817a037270dd0b10426084470d50b19d32083c720414382863e542708fe88287136c26e8f96827f04fc0cc8142880703ec201428b85ee0a2a857c6b10e713fee1798ffaa15b00e419550ab863e0194063835ea1530a3c80350a79f1e0ee46ce50a587ea2e92851c72921431fac380509f833a42760d780dca1371e5c84cc7e10da1425e08f8140a12b1a0c242854b07a2424e2b7902b0eb5183e308860f09ad42162978566840f076c103500783b6401a7c2d0911f2a42147c25091a1220eb41d58da2a1233f0c1dc8d92a11f14c41d0839d0052185c26b508d841e39b2845c4e70be61462844c18f01a9421e0a58432a10b0ecc1d58d82a10715342b750818a9a07b411543dd8926031c1ee507f9a4634d41dc8cc2a0fb41f47ca83b71b4541f61da83bb1b0541ee6cf8fe107723e4283cc48503823fec24f90778e621e763cf879ca0eb0bdc1578ffaa0e704740e582c1028141c6305814d05a541be17e861d0aaa19c2836c48f05fa187c338506b8b2203ec12e505d897641742a0506989e601641a4407b83ca01ec833c6e30d631f64358506580ae01f2300c42b0c4612022fec6010cae17f2831c7ab0dc9418631483bb0a81417e25d905d8f521f5c3d141e983a600f40f4505b8a4e14f282cc5290a79415e0e1813ca0ab0cac2a0904f8e761eae3e487aa8df3413c37c50538bae04a4150505183a607a23a8c751209f1f5c39b504d803e005c045504b826204ac0d9504989c2010c19750478b1e187c12f504589c609d40f450438bae04a420a5041863615ec07283eea07f042481ec6e70d971ecc365503b8ea21f5c35b50398bd217bc33850378c26111a81ac48d0955150e27d829500ce082229fc543095e14fa819c133206304b40d940eb81da03ac0d943dd8aca0f7219bc31d066d400e0ee9002a05f124c1ee47498f261d2280ed01d0df140b6329856f0fd240ae3f587b4a0531f5c3a84743863a0cf234fc69f0e85406618e9018a04f1f5c37c5025804e0442810c5292041001e00380030a5208823b6c11f03651a9e353876ca0470c7419d50218f521502355c6ab0df9407e2a08751203b1f5c3d4501b8cee15ba377c7d90ddd4066275833ca02f00dc0198d5a8eaf03bc08846ab8d561d5a37dc6ef0fb21bea376c7d70dd940560788110a0270364808c79b0d871ef4361500f8246049c0174121824a0484017500d82360464017500b8c26055422350098162035a803c06b04112b5e247838d07b90c2e179830a8b7703bc12e45b58b7613042da49e195ae0adc15482b513c12b5e8038ad7055627fa803c2ad0572275a802c92712461074490500381de161c12e4f59838604740a04f3fa0063d641dc8f3ea0070ecc1d68f4683cb074c0f2500180c6019c0d94329862a0ca27ffcffd1ffe00cc01b8d489fff3ff4664803d19713ff601a803b008232ea7fdc1c10611) (ReplayFast.packedGroup 6 0x4796185862f23c71f0c395474f8e9e1e6a8ddc10f237547863b9840aa3bf0704876516ba2d615b28eec383079d476e0c791c0a3b31bac3a051d7a02212828ead0a10d7d04e60d48138a3a7182c1c28432a3a302d41e851cf8d6a1ec28e6c1b908be43b28e5c61f089547260a3816ea38f106c1a085c5022e102a2e1c60702920bd422f8679037612143ca87970e3a42643e182d505a605bc0b8862f0c5a421c04885290afa038c051853d0f52409c38384bb044209442e185510f45471608e82a0a2f3152c8bc51c381624706185916901a9095e30c815704ae0b7a8dfd16d0ad946f60a68432a377043401751b9833606a409d51b789f646d602f8206a36744fc24f5089a11205c28d8c4fb040d46be33d830aa35b1a5488251ab82aa11228d4c54b079d469e03a80d6a34b14141ae51a388ea46860e384a4a33f068c06e519d839a12928cdc14b08b246663028432a32f1c9c3f25195811242ca8c9c4730945464626f81e9231f418c2a0518d871a0f728c5c34b07be15c633384168ad715c4323856aa31306ec24f518783724616342830aa30702cc185918181ae45a6362873088ef11dc8b4517f8d0e0c2a8bed09b02e143b634390eca2f704fc08e82c8a2f302cc1e7517789ce14728bac7bb0add45ce0b8909b093d45c63098448a2df152c1a083d0a2db1ccc3e0516ba2c212828b4c1c70951459e86c808aa2cb152c2b75163893e45863ce87bea2bf1b1c06b515d8aa608aa8adc4fb21f5456606b91578d8e15ba8aac17101b21b0c36951538d4e1cf28a8c2e104bd453e3028430a29b06a40a0513f8c5e44d63e18796a263451c88bd01101ad44160e69034a1fb071c81a50ed861643a6398879d093d437e1e483c3071a11fa86cc05b00ba06ca36ec6a90db9404e8099146a1a706543d246c78d8e1f02866c4e12269430e2ac8576a16f0d2c20b50b58166035a856c0fb0b22097a847c01500420442843c62d09b618ba119c30104651bfe0eb86fea0ab0c5482a507d83b644fa83dc1db220941e617f90eca0eb076c87e46c983b21b22830c321216d41160ed9130a01300d40834fa389b641823f8c2f320f11fbe83e907a8fdb123c88b47eb87663e8a3f4c3b921bd0cf6190833c8fc30be487447df823a43323edc2f321851f660e990d28faf0c5486c47d1862a42b23e4c52d21691ef624390868f3f010482247938d0e41d23c3c321211d078e0e981e284530be4114421f83ae087a111c1d7044508860eb82208e6b06f4804449f890a127a1a4c31706910a3617b828c83f707540fd41f983aa07e20fbc1d503ed07f60ea81fc84570be4115438986320e22144c2f705110a1e17b828683cf074c0f3421d83ae0872184c2f306110c1e1798306860b0bcc182432b862a0caa193c315064d0cbe18a832e87db0c6c1f64347862e0d1a1f4c31b07d10fc618d83f087d70c6c1f54433890e10ca1e7c48b079d10be243842e8db31cd436c47338e6a1cca392c7350e491c5e39a87168d8f1cd436341958f3e065236ac79f0da91d8e3cf87628e4f1e7c3c346c58f3e1b12009c72700251bae39386ea8d7b1c9c35e46b58e4e1ad2385c7270e151aa63c986a88efb1e4c3be46bb8f261aea3ddc7bd0f751d863de87608e9f1ef43a747038f7a1c0a37ac7bd0de91c3e3e8870e8ee71f443b9474d8fa21d323e1c7e10fbd1e063f087808e3f1f8438f470d8fc21c323d1c7eb0f451ab63f586ac8eff1fac3bf47718fd61dc23adc7eb0eb51c763f5871c8e271fac38947b38f661f0a3c8c7b30f211dee3d9877a8e371ecc38d478f8f921e3a3a9c7c90ea51ae63e486b88ef31f643bc47198fb21c6225dc7d709751a763eb869c8ecf1f5c3b346538fe2194a3d3c7ed0ca51e963f786528f471fa4329460d8fb6183225dc7a309751b7e3d384ba8dbb1e9425d41958dba065236dc6db03291b6636f81948d5b1b640ca40138d5a004a354c6a900251a9635280128d471a8c00946a18d42004a34ec69d00251b460dd8485093e1e5c3f086d1029205bc3ef86070c5a1e543f5871d04da0b4a8a5c3c907454526025874285a30bd416842d385ea0b4a16ac2f505a910c62438430881b1224206440b8912102a1e6c48b07990f4624583d0870f0c641c3438b86320e2a1f7c31b07dd1276242849c8933121424c449b890a126a895c48f225544860e0912086770c7419d5037891e40da255c48d095543ee0ed90faa1c3124487050ff864643fa854c5052151451e0df90c0a28b1a1c7fd50db8a5a436a201c5910805412618a904883d3137c0f4504783ba411a838c2f520e141a618b9068a01711c48054235860208d21f0c49307c10ce618e83388887123c2214335863a0cd21d2c32107490e7e190839e873b0c841ce45bb83ba16ea1edc49307b50f6624983d887bf124c1ef429f85fe0a7a151c2ff05450a9617f82a487f70c8c1fd42df85fa0b7a104c1db041108160ed82048417076c105425983ba096212ec1dd04b90ff619183fc8407076c101435d863e0d7220cc4910831105e2488416882b124420a429d85fe0a72150c2ff054109860ee826084b7077412d425f83ba097a1afc31f06bd0d6e18f835a86af0c7c1ab4359863e0d621d0c32107410e8e19083a288030c8c200441189221042209c49108252b5e2ac8ad68897123c2254447891e111a222c48f0889)) (q (ReplayFast.packedGroup 6 0x4d3e228899a9823137460851a580d646929a6c68f0bfd467e0cb919ea69701640fc4cdb89f64cca666cccd04d609b46644ccd999a09d466d534985964b129a3c4f906b54cd6024804b266a334a9a2c68f0bee4cfe3338576a66b012499a933ea687184c221534183a61e7a99fc0491a6d4bc6024804b09d613a4978533d81260ecc05340e78636039c047869ca67711ec241815508954ce6004807ca66f09ac6f253318126149c99853358fb2338a999c28f04114cc61d98388a6070a3c12e52f18982136418d8e0701ca4cc47fc8e7d1b66351c99981d300620064134826f25e23ce47bc828f1d9a083c02a8efd26060792999c0e500624342998c7d91cd54cbe3b7932d8d9e041a868d0d103d14bc6134825d1e71498608f8412a03f0d8c660c3b9065530362eb9260980b024c29383b3203e0e22601c03d006e3302600c58517ff10d487f4a838d0e127a0fac4e5008a41420f9cc05185e30346018bff03ea30020f8c1d503e207cc36e41f581c609a462182fd05fe0c0453f8a8303ea291a10dc0e321a107d610d84e5008a0c540ea81ed03ea4bc21f7c0e90afe0fba995c3ab0a4e15023eac7330fa94ca63408308a64f0ed43eb4c0d981a30ba992c6ed03f14b4626484c10a393046197904f0a793036602932117fe310c02292d103aa30349938c1104ea4c943cf532785fa0bfc965532581ca4342991c40b067e0f7a990c2fd05fe490a98fc2410a354c7618082fb04853e8e2948fa2a6374bbc9635319a0c614f297cc0930711310e62192f9254e19bc32e830105f6427c98bc57704854c5637e86bb258d4c4e2c290f0a623079c8ec832aa61f42bc196530d880a43c2985c6f906554c268138222a60f03a434e4af1855e2bc2982c43507f54a2e020821325154c0e0488cb6a60348240f352ff82220bbc2dc52fd8122029a97dd29b06554be69738c42a5ef005419c52f58a5a0e22979c0190e854bc634e86e103cd4bbe64b816b18314bb61f692eb8d4e1d1a974d06703c932de35486e8996731ac65985dd196d4b9e17f830121d54b9628a85f6a55f0cbc9578740a5c713a48a452e181261ba435d80a8a5bf01841ae52dd812a14b41c552db812602a296cc31700ae1aa296bc5850b614b560208106a5a713a419a52d185fa0bfc07d859104c14b3e1bb8049067114ee3d5853a8e0710d424046db8e061b6a966c1072266169a965c58704b54b268fe80a8a58f024405452c58a52362a35cc6b90dc94b0e02b8348a58313ac19d503d8082041c81e81e6a57f13e41ae52bd8afe03a41f652bb8b4e4ae63d986e6a56f188c95ac16305e14ace3668106a5570ddc95552b18afa169a3e3c5a70f8e4abe3759050a55b272c1578a8aa55713a419d52a98b0a43fa953c2ff06024a9602f8202a5470bd430387a2a543045c2e2824705520a2c3ed929f8e261ca294ec685238306f48e0529ba3b2079294cc3f7083147d62c791f48513170412382ad051118be303862ea52f37b47b382751c854a5602081e2a527028c0db8170a523073408f84a90cae105a947c1cf095547de05a91f6a49b047c09d4775831e035a3b8c1bf01664934250476181661dd43b887610f2a0f44323926aa51b00dc10984e304e24a2e03e9289a0ce079a943c055007201f48578328a50b057c30f8446a26b19e489a52838d2217ea940c0b7017200ba93fc151029e49f60428081005d484e3469212a4f745a41845279829249de30382d2a4eb175415252738cf2114424f5271839e40d2937c68724d549b60df920aa4d706fc250428d8b8a045c14647a78e2a1c8238fc71f0f4d49a622f8a30a4cf139419652658f761b4a931c459179545f68be849ca4c304a420c4fcb8b7e17827c4c3a90fd63e241dc8fcaa4bf03e407a81b29353116c22e844f1351497622d845d1345479633d860508aa479292dc2fd02a606ca92cc155072611223eec6050d0e053421987890efe1ccc39287dd1ff641c4133862ca4af159406383dea477045c91d5255a14608a28bfc1c122fd46f630591bc8a43161c2db451f8a3e12f42905089836e1b1436a9088a3d7028c0db91eb24a7404406a5251837647aa927c6050c5d48b6916816ea08f097c8238591088d49361e7924b8ec21e6a924c29d0ba2097a923c24720e1491612382d2a47b045c91e524381de0962920c129082d48fe08f8416a26b127489a862ca47b122417a85c5048e0a2c38bc7170ca546ce33c91b2a4771714145523984ce41c2919c39502ba11228f0c38d24651d7e8f0875ea46f045c2e290d2a46b05640d952338caa1964918c449034640ba917c6070c0a2c3a916c6d50e451b4622f86d0a457047c85b522983461122913c0a7244b1af43a052238d521bf28e4c101239148863a986a2a43f011c86c802ea43b012419b434f869e0f6a90dc11d027948663469104a42f12fc26785b6a42b139c2db521388e612a2908c7810f2d483e3938432a3f71a0c8fd520d861605c436a8730a3271a348c9520b81660352904d1d9065911de3468476a40f053c0a8802ea40b1614879475d8f021d72901c07522b1480627585b6a3ff15048fec6bd0f6147ee8f49146a3f3173c3384385870a47de2a983cea3eb162c33851f38e621e7425051f1807e02a28f7c0b101a947b63338234a3d7117c33c849ea3d31e6c3dd90828edb12443b651e78cf6) (ReplayFast.packedGroup 6 0x514e33c9452a137167433f909aa8af06ec45c545588da1122a24c1c12891514e22d8498a8a31674518509b893217863cc87970f9e1f0c2f0864b21cd1d7684d849a870b474c3ae83848ebf02d408b875ea89f16744e5475f868217143af447188e246aa38fc4870e3d38f601380210191384e09482a48e3f0bdc38f46d78dae127a6f1ce131bc638f473e541f9bfa39bc6df826d1c6d426e84d93ba82eb05d4a0f4e3d84da09d471e471785ee171438b828ca89b33a41358d0e8ebf1d7c1e8544b88be4482350c6b10d41110e224844302b243c2a24c45d21d24512a23c6830941511634184989bc7384c6e14dbd9bc636f2a21c19107a136066c08d3ca5134a2403b5441808a0cba7d8cfb11a6901fe01b807ea87f0d2c2b3543da04e362a6bacf3f1af635cc1d58d74996f038c65b543b82be055c200543982520a8aa1bc04503cd4c9699286e0a86b1f3c2ef40078a52001c2a052fb808a4bea29dc53b0dc9001e3d487b1204e1bac00381e49f633e541b28fb081a34044068534b89e64d2aa19c76307a150c613a8ebaa82f0d9c7d74d139b9209ac6ea4cd981ee505a666cfed1b520ee47ce47818f021caa0bacccd19b209a4689417382e6061c0ba542f84ea4abaa16c5d90a3d1b4633c86d0a8575084035856527b550a603382089cc30b1c28f4e3584da36da6dece611b7a09b471a5427a15a0a92a02c67f2809509623686409743399c728836919c52e4e5d0841d1725508e0af82dea84301ac103429580ce0a52a0fcccd19d9507618487d50bc9506e5498e5d158950662ce8bcea82f0b5c12f54158cea16742f054139cde099c71b541184da385aa07d3f31ab507e637d81f8852b0a541044e5386c6396a727ce531c9e337c1b18ce09c9f0d9c1b48e4ea80f0ecc1e74e5d8382501a729cce51ca60d9472e474f8e9e1282a06c69f0691502e01a8cdea8134fcc37c87e8a80f1a1c8f99144a80b10849c1d3830941500e2e085e4a8030dd40309346a7ff1f3c3dc53fd81e609729fdc06106b5165e2cb84ba8213042400680a8a7f3053c07e52e9806e4ba23f2c67b0fc9434601e90d0a54f14bc8a5505589ba4152807c5cf201d428e0de90a2a03f00fc80f528b84de4a2a8e1c1bd238541d695390748d9309b43645061860241829e9d3d31a654f4607b93d0a78b06fc9e252af89ca4aba9c0c03d03c94da601f9380a4ab4da492a532b89ba4caa931c45324c50e1605a8384a3a705348e951ef837a47ba876c1bf21d9420617c9080a7eb13949fa4c03808a300a94cc5cf253149662379258a35f06e48d753f7839a425a3f4c3150fd11f260eb87c8a017123c80553f5808a0caa9f9c0910a5208829f8c4e106d20cb29f7c4350745403e26a84d3201e00bc1a98416a7db03ac0884391872203041ed53eb808e13ac1b99022a483175c92053e989ea13dc33852cf89d24b3a9f3c5c105154f960aa8446a7bf185c9ef53e380d20d629f0c1a1033206129efc15507e611bc22353dd8a5e0e929edc4fd06b54f6603281b2a7af02cc1e650a3860a428c3f053379a664f4c7c94f3999fa330c69a90bf19c537f66fe8f2184d209d47974dfda66e382a6f1cde304d609a46fe4de39bc609d47904e139c263ce413a8de89c2709ac1348e12a7ab3e0c1358f0ea7a70d947d74c6b9886083463552e9841e4ba403b53d1834e06949e7d1f504bd4ee624980bd03651e3e20e93b88ed71e3c3b553cd94ea02c449853cb848e09e29e4c54b22e94f1e7028e6904ea3f8a2aec55d09ad4786233838d23c212a40cb819b0892198481753c58162494c8a347f18d0e1fc29e1c0b30a960f429e0c099087a0e8a957c045255d48d632c86610c81483e34485f68fdb07243f6927d091e48d23f2c4550c0a493c8f287e5030e483a9dfc54b26c14ef60dd816ea77706ec0b853b98cfe3f2a979c4c125e54ede2be8250a76b09d41368c24a767101c95e53b1858204f29d7ca27083a28aa81fc041207e079a9a8d35113394a6e94d832ca55b4ab453f479f83a61e7c85e87c8a75b0c341644c8f880e323a9d5c2e704b54ea614782c8a74f40fc82853a5851e09740109332987b12442498c3ca7474ae40f34c3d98b2449c61e53a1a5d201f2980c04526014e7e35a874aa02706fc809539d8596097a9cdc2cb21ad4e6618a8fa3209e1fa29cbc7410d7a4bf29cac4592727117c5df5391861a090a912c32f244a02a29bbc16326ed4e3e0c1848d091e4de2890c1c10d0e0c2483b9120a71b4894195538b816606fc8ebd1d701ad4e262c3938781de097a9c2d2c7244a1f5a351c6a30ea64cc29c1d10f0bc94e061d6832ea65b4cb43a0537f891a123c4d18bc508a62f2a9bec2cb05e14dee2c3825ea19300ec072831b21921fa29bcc63f08fd4dde311847ea6eb123c249839f073a005c25f8742a6e7011494d832ea50f083c9435371820e44cc2d4536f83764db69af849ea6d72cdc8ef8bb6a6d312442478451176949562488bbca193432408147398ef21ce27fdc6871ff602d42a99254a6cf03942bd86dca6cb1a142a581bd26c745d418453618d06451c9afd1610add1c7e305871f248d4d763428306a2eb45d4397535ba3c618b203fd2e900fd4d66248848f26a94d5e2c290f8a6ab03c41fe44038646100a9a9c27503cd48360308358a3b7118405181b70cee476c90653519346))) (q (q (ReplayFast.packedGroup 6 0x183aab0c6890c81420e1a592568e0319f405890830e024202aafc64f0add38d66a4826d1aa9389e71a8e26aabb00a41d1555b8b5a483aaacc5cb082d555e1fc844aa70b0ee49c255558d22128aaa9c54d0162480aaa8c4e92045553e2808670a8a35144517554da1ba06127dccf9f1f723502205c41f0815552e087810d060244940d98151237555260de92a0aa8f076c11a55458036008c0455543a3da0a92aa0c41f177954fe0328358aa7b06f4185553b837a1a149e4830aa3ef19f42b747058aa647dc382822a8817152c33e856f0f721efc3b9840aaa7349ec06a440b8ec6102a28bc4c90a2d51de2669476aa6f2d944848b6f26ca2c4aa9ac08b00b601841ef553380c2022aa98c04b066d54be298839c831b1cb439487150e3a0634145552d8cc219542bb552b8a16144430754c38cfa530aa13c1292482410c94c9426aa530c0c12151f38d0207048a2842123e5549e28785090c1d549608e82a48e0b1d8c38251bf839a042e3489034820b1a148df8306800b042c0028104aa472aec54588e926ca2ab2a90c4f906ea146a9b7c68326dd547618f951ca9e31a0c33c8b52a99b2b2c21c8f5ea03f137480f549d89ca53c2a1cc67d293947462a991d0a7e300e49f8542189be4e0297ac69124e111c63098470a567175ca1c52998a0a508292cc1232531347e30d925895d303949594acd9a3e2ba45668b2695d30abc15d8ae8959b0acc5664adfa99a511a565d2f515be0acc15d8acaa85713fca154a35946a281a56fcadf055e2c62a8fce71041a3b02a8ec4fd09ad546e7b28d7707723d02a8cd04f064d4e5e9cb832aaa2f3adc1068e6a89eb13d4274851a88732db45b8841d16d1058621c8160aa2b085ca89c6f30e595446a888f92a7b701849ed551186c63ebaa87cd9d1f7a0eb47c7550d86964902a85cb3b12de114c59c550980be53b2a83c45708ba2efaa82c96103da254a988c4e5008a4c420fec043008a36fa02cc05903f92d3e20f8bb8839f073c8584af5969e0abc15d8af4aa0713fc10251638d06458c2b652f593de283415889d8a11b4bd4a604e9f93de1fc45054d1f943a27c415889da99ef33dc725908d19d533de68f908d041a33da68fcd1f041e3a7a846c2130422388a761c3b920a939ce75c908d1a6934fe69f8ec3041e39caa80c9f10fe22862a7fcecb1cf6083c6a254fda5ea46125a7cb4f05662b4aa7dc9fb13be0ac451f54f9838206ec49f52f5a2da52fa04ac09525e953de6af820f1acd3a86109820f1d4153d61088e24a0cf419c0f1520983ea13940229208a9e707d48ec93f4a9c700dc03c906720a133d6a718ce91a3a083467a54f189ba39eaa77c4df09ca3e92a76c4ff040d53ae27f822f040d53a62be85a8a9cf15ec2d4475d83761d72974c05525d13a7668d8e45041e3a729b6c68326d953966978e67041e3aca51aca35083e108451954e1a9ba5382a71cf6304223adaa6ed4e329ba338aa71c21104263872a70ce9b1c86083c68c54dfa9b234caa6ec20d19e1536e716820f1d0d5366735820f1d6d535e1e990849117227c449841d111553562bd8043219952b62c894aca9a7010466854d189be079a8ffc529012247fc05354cf80ae015475454cd8d064d7aa65c68522ea461aa64c453170d531e00a94a4a98b497c1fe54c3a6be511a9dec14b08a64ef2a60c68506114bee27292faa97f1a142b65445a88a45868b0856aa2d71a0c8b554bd83821a1c25094bba0ee45faa5cd16d230952de0cc81a901b952d618f831d06f518be22a862ea87f18140a5845908614f9e260825ea3a7073432c9034a32f13f4a1f5173834206a404d900c9f174f9c0c6c18d05a53e260df91728fd71074a0e43a987523e243f583bb076e3e2a317c67b23a6465c3175173814611748b954158faa50520fdc05903f552ce29c862ea20f441c26b4fcb8b3a19d40de82b70fb61f547e554b188a225caa57c1c1094118ae3e1862aa8931a1ca2440d181a2127a9c1c67f0b7e10749c145e38f9e16742f154ad81f61002a55c59d12513ee61b28fb8a95314a482a425384a60bc2708ce111cee09a479a54a79eee35e41dc8f448e9f1d3c1b654a589fa0d7a8d9c5392365528e6e2826d1c7d52862c3825ca93f02f41ed549d8cfe1a045a6549b84d637aaa0ec681283901ee01b807a9d57015c02a8eaaa93334bc7c783651f55525e2298b6aa92b13f41ab548f897a523aa49c97908a62d2aa48cb37167e107c589548f897e159aa42c46108b22e5a336c66f0cc219b432c9484a91b14bc1d0548b802a0442a21c0f705ae0962205c5bf0682510c2055489848e48eaa43c45d142528d651f841b1469521687b820aa90713542005481848e0b42a3fc1ed051951f63b18730a8f30d04a3c84a0a8f713d428d5479a4964742a3bc02306b551d626484cf0acd51ce0cc8414824b0a8414f8125040d51c639182d28bc34f741e1449d8cea06ec22f859d0bc21272a37c4f50a3148b693c8149245951b639886d5223515762b0855ca8d7028c0b95469a47e4fec9fb546788fe0f1aa32c323063e1042a31c1dd0646164426b5461864a0f0aa2fc6590cce047c2fb85850829500e1589402a1df047416290ee9c7309b471c545d8c16053421846459cbe0d9472b45e78b0a16da2f1c5e70c8a178aa2dc7d91fa143a60e0868708b643a4a2cc2b50fb5) (ReplayFast.packedGroup 6 0x11494d55fd8d2657f2b1ac1c32a9604f2b19c301017e02640d9563183060442b17c5010b960d7ab16cf191b41029e04980a6ac5702f405b83a0ac530c7c1a88123082a0fdc26b562791a20ac4466530189ca4c02b12d0ad20a54bc62ac94a4866f0cdc9788334ac47047cb07c5cb0829492e0a5960ea2df02cc20d916f2496559ab10c1bb08a6127ab0fc4fb2bf529ee1598a7aa4531a24914561ba88e1e643a6836cac33469492b55fb823a50a2709c5d71c2537de6fb8e58a62b10d4a564f23a62a4b123d3c247248e1e9c91d476fabf6449a25ac3b9096a3c423a5c53108760e8a35ad587080112e621d952e896b3c8c1d38de525c63caa1a4c0e5063600ec02b8367080e1dbc25c84b506921d2c36786b50026040c04e80788edf039401d8057080e0fb4b0c876ea9c7538c37480a30d9a0012792c27521a13c8e1d38f2300321d0c2748f2a9e47586c7918e371e4a03943ec90d11e5e3cac137957d1e05587627585b8ac331b3c35a8103014601e2791d61b2c320ecc791561b87763ca2791d6151e4558661d384c10e86005c267961900de03fc1d983bb1c6e3ca47958f2327de3c943ec8f2f2afa04fab0ccd09074e4b3c79556178b0a585621a8400aae31734ab85613a2d2034ab08c5bf083e1792318c59d0c61583e0dd845321824844218560d897e133c2dc560b8196090ab04c62305e14cb6021932ca3bb1cc43b1854b016647741e251f9892247e2b03d1f504c10b460a482d0a59b15ec07292ccab4308b410340d9808e5682069c0d303120362aafc67d0e5a1cbc3e787bb2abe1792b02c19d035604eab01c0b32539580624f9211086552ce33b94b2abff12f426485b8a2c345848a351d583da02c42a687e123aa035aafec2c32a8317342ff54838a9a4d7e341935f2acd519621b83faa89f513c4ea528fa51e36929c2c31d1f0909460748250a51f3e5c1dc8fe89e333e4c3f2c3b91fc911d633395090545071eaf481c7206a195c04284750cba123408f9465082a105c03087e501f303e4a4192069bef564c78c82691bed431626e84e11ff13e761dc8e6c88eb022423a46b9807a414435c80a49def131c25f85189b53132c2618518969f133426285188fcb036c0d944758472071c8d0847503a24a3caf4810b08ee36a4a488ef707063e745a78b7316d62dbc29c87e4969f3e7428f8b4f14de2f345e88bc30a9a43125a7d541169e14e47f24f9d970a2e3420f8b569def4a3c28f921d1f0a57f26d4d1a108ea071c947810b243a058c28f8da91f3a3fb477b803f270957f65ab8b85171a107c7ec55fba086401aafcd24125324acaafbc2b70b3a09e2afac5cd054157ce27484f906e21472af8c4df26325082af7c04727da05e482553d1823a0bfc33882a505ba4f423afc5530ebd539e2948540a74726245c7845f17114c968fe92c6a44f075c048869c9f17124424983712bd51f2e9558ca0895f489c3e844ad89c64e8ca7341f981221f2c25784ad03f208823e5c1e50f961b84259902704411f2e99281e48e270ab412385c10c0e19d42ce87130f96177a389c7130e3a3e2a89ac45f037644d283bd56720ee5302af6c3010ac619c28bec1bb22f957ae27c8356ab97577427584a50946065c34892d72b9557a623591a0abbb1a34aee55cb888e1954251415d82ba572aaf3c11f2bcb070c09d55e382aa57860e18184a3c718b48f19328abbf195c870421ba52a010410d55dd88d2128a3f3c7e70e660c2aaedc4f925bd42de2e590b6abb30de4ada837e8fab1f542ef55d78f524162aeac4eb0669574e2c290e0aba30dc419a556f8cb2195cab755cf858e090aae6c34b2456199c1ec55cb82b200baae4c68f0ce2551430d55c78ab251eaae2c413082206a433383dea8e7042c2e59472aabb557426b55c3869a15841ef52298ab2549c338441987b20f6c33381a90831472e1ec83db0cc248a20afc15f2395186e30b861b09ad57062ac902eab7f02f41ef55bd8096408aaddc4f70b9e135aadcc6290a7d56de3c88464ab6b01243a155b3807e0e1c3a8832aab631a3493855af8d1e15daad6c68f2b57172c2fb43878916121c1c355a98a52087a1f4c487091215ec1f4476b890e12242bd95a70ed60fa2ad3c487090a56a23ebc487091215ecad387d6ab5318a423155a7a2a60fa2ad2c489090a108c1f595a38ece1dda1c3c093070d0fae243848901ca0faaad0c0f1005d441e18e8331220d0d1e02b834684a315fc12847058a4e0e2a05ac0b50e09567e2d685af0ab9567617f85cd0ce1566e3429552ab2f01acacb55998a1e142426b5001a002082aac9d59304ea09ac6f04d6f9aba09ac6b746458c8a33a2acbc50506b556562e98416ab2736ec1368e32ab23044409d558f898e12fc28e558da3ea096aac5cb73153216745b847c789c61f1a685cd0b1a0e0d8c682558982964a4aac3c58d0b1219c2ac2c5cf0ce2163420c5583971e2a842ce8b8cab0313ec104557f8b061604338557d8be6432aabdc5150aed469e0de91a6a2bb02d48ae55798aa607b43f055778b92171c26b456d8a9615b293dc1bd24f555d608e81cd0b9a448c162813d27124a0aab9c1bd01661a148acc54b22b155c61629078aadf0d2c85b81a907bd55b628a934caad74cf481d9330a4f749ec06b556984920a2aab1c50d2ac5559e341926aaacb0e6c1f055638a26)) (q (ReplayFast.packedGroup 6 0x226c4408847114620fc98f889ea6b70aec6c2531f8916152c17b85c10c0e40b2984c46707494b96a7b8cc49ac7358c6ab820f197d49be0ee81db0cae19641529229835208d288fc0c70aca551a012c02527e536de1558db6a22f131426a85b8a1d3157c11a4fc98d0249ea7e3c01d0392043c94080dc9f530074a9390ce911f223c9374f878aca523277cc1c11dbb152c6c24ddd803a1a3c28a911e9b2f199c32c85f68a0f1724283487196d62bfc5b487a715b520b600e82c71b2e20b426484d5092606bc34785592afe561c8fa85c70b26130430780c5018246ec30c8da7089a588c8df82c5054e02f4a0f88710fe22a2a6d3c19b03460612416c3551b4e20b2694c049011521ce33d935b060d21c65e58b07176e248c5768ab92a922cea416d1bf0ab21a3c1638577003a156405e80c5035e124c2f690b90a2a1424287835d07b214c4aae95990c26572400d8339105a21b6a4c884b9df23b741b18d28905b2054416887110da212c87488729b4f00741aa8d970ab21a3c05e81a9033615dc28a85090a1e369c1c795990036551409d902303060f221aac5590d1e02f40d781a90336124c2e59623216e556433883d506aa006c2629545249a43fc8118437077e006c26290231f0a21da1aac01d035255641aa96230d1e124c0d785590b9619c485b8d97017a0314060819b0aee46ec287924d0c3654d400c84009b2f156434781af092637742e596232b0e365c7c3802b08013e66343927a9f0f00743478493035e156433882c70aee3df491482f09f03117c3f84f7d803a186430e95989bbb00742ac868f017a06bc0d4819b092637742bb85ed0a2a3df49144ddd8ab21a3c2bb801d1bba156416380bd035e06a40cd8493217214542848da7071e0bc430c95991efb006c01595452b213dc613587c69eaf34c41b38fac9df3348c76ec36706d23dfa6eecd970ab2031406081af0926377485c85150a120d741ec8531074537762ac95ae9baf0b1c1784db78e2a52226d4c1bb037206dc4804da78ab21a3c06283d92af60d726cbc5590d1e06bc2498d97217215da068c1bb08ba028c0684d97858e184c30f82f09b2b112c22286130905364600e81a9018203140a080d902793636515894713ea512c5184d858d0a4d8a196c4e1065935fe10494de914b1a3c97248a186ca3d3a239c4732aa91c6638c86e2912f52ec937488fa0221cd2446c5cd05451a862a594be863b1a8403e401d863a00721a1c34307ce1b7243dcdb71bae09ac6ee486f837e445a2a9c55328f118ae315879690930aaca3f480f856a1fc23b0c54b29f91ce60d0813c875747a492843299b2e101c074857f2b460fb2191c73906510c8633d927a863f1a142b7431d8ec24e1443d831d063e0c8c42483ab06420ecc4078d8490930c7c191888d10920eb46d384071b21203e2038d7e86430c7418f83210646203a1d5c3b9075621ba446c31d063e0c8c7cc84071f0121be18f8321064636342038d948ec31d84446484f8daa4ef2424c31f06420c8c7e384071f5121062038f829067052c36b480f9f0e101c7be47fd8b9a17ea384c1b9029605ba377c6050cf618b2269c093075a00f4272852d065e4c2439b44cb834e19c2261c4e5286d07ee2e6829e805b09fc12887090dde07ea012d0272bad00767ec802d06c252d401284c30996007426943f18912121c1f844d3a63e022a24ec4e526e500b6016831d0642543a016c87b1cce127417784d3098616e48d18833296a0c7c191802d025e104c43788a5112e223404482e905ca1ff44278849037e3f2c95088a1058a210224ece6709a6130c44785b9106621bc40788a5005a52d409b82a7063a0c7c1bc8edd114236a424e84ab112d3b7615382c7237e213ca258896911f399c41994c3296a3b74016888f101e0a9c09b82eb2426213cb2488969dbb0c74190863f078d00b6269802d063a0c8476e827104c63ccc7e48f9f04be4fd416587372cde3be276ec4d3005a0c741908f071e86097c9fa82cb0e6e409c76e4f079e0e09ac7b84edd9eae436c76e5673858a09720fcc03d03f159c601b84df26320792a5ac31d063e5264a5a566fa04e436a760cec1041e39c2985d30b27e552d6a5a886eacdb09ac866566b89ba14f482787d0acd3197c32a85fa83f713cc0fd4385889e0e12a61c46d2985494e0df80d4a2c706fc929849e9cf306fc8b1484f863a0c841e18e79109d4e1618e83210785456633e80b322b139e619093849c7739e471d82671c8d35be6b78daea9870c841919342a2d7152c8b545c3a4a21b442e151c78842530a3b0c31f064649821a0c341238e106c3b05667a6f642b407b9036a25f173414f912f0249486e162921aaccb14e48b1414d829a58023a7c1bf0e9d598e5038a2b084228bab30c421167d597eb1190ad22455976338843f0d69596e2108ab8acb314042eb92deacaf412c0c2565582b6026ab29c9410da2279ab28c9e70e26283a36bc1bb08a61b5ab27c4210e9d5936227845d1335564e28085cb25bd4f6e22d8a30a53715649ed4df7ab2637da707c4e52535379e2c285b89b83383c6e0826b1bcd592e34485feac93114c890476f87ba1dbab23ce1301f6410ab22c46d206d590e34890fcac8309bc980563f8246583ab1ec585080158ee04b8532ac73199c32c85fea9df53bca4e8e56ac6f16b42d784d6a537) (q (ReplayFast.packedGroup 6 0x54aa414c01d2b31209600e91728abb00742ae47ed803a1fb2406c01d24f9201e00e927e900b00749404801803a46ea3ffc01d1b311fee00e921e8feb007482247eb803a444a307c01d2175135e00e860e824300740904355803a4032017c01d005d0a1e00e84d6845755bc88241cf9c6a3582011c8b100460c340e7827d06aa0b24115911705ce211a115c1db188a17c42f582a70456445c177880c84570b2c621816305e218d4338854510b200a40dc83050e5a1ca438a90a104560644143824710610d560e7827d00460c341aa82c88f2751b418345b380821fda1aac8b106aa1fac418435586aa008c18682a7116216cc01581db0036044441488071ba637546da8d4b1b8e06e40f483050dc21b9439890270f561b549628fa3223516ce015801b022216ca1aac1cf004622c417783550fd61e4a1aac1c3061a0a9c6218029044a13540158829107219ec183872d0e521c54850828d22ba20d4417811f2c4610040aa83550ed91e4e011830d116207740ed85b30306555444988590f26388c74a826b1d9d1e4e45885b3030605dc01181cf025a070c1778163188600a40ee81db0f261cb4394870f0e2a4284424915d0ff61fd41868029044a13543149255115622240d98355a7720d5412147fb839e008c15388b103b638946b493cb1d123b240ef83bb1e45073e0e78023058a20fa3fbc57d1ee11fd6748826b1c411fae0ee81db0fd638941348e968fd707740ed8275282116ce0ee81db1a2636d20e7c7eb108600a44588023054e0c3443487f50e5242848ae888703b60774709811d054a195c3fd82410b661fdc0e788ae8ff71fec40247f7a4e2465445447f5a6ba0c1445a81bd048220123f5c83f0fea076c0ee8023061a047415285bd005208941218e13054e46b43fd87f70ffe20040e087ea8ff7008c1868029044a090c8d6888b10b11fd60ed81dd1c2609045a7811d054a195ca6f85b384822d3c044927111523f62011c0231162076c2d98e1910761fd43fd88248feb008c45881db0b66386441d82b90ff6210a2d9c8b100461fd42d9912510770aac1598abc8feb008c1208b4f113516ce3fd8023116213540ee84c503b6210c3fa823f05d62d3c41285b31d2609ac15c8f788feb00a43fa8023108622c40ee81db10760aec0de83050d023a2c851872d104a193c3e7826b0bbd1fce3458576804707740ed81fb0046455c3f981db03ba22c470b84d50056131400d882504ca099c6da92ff1c491fce45884d503ba00ac26281db00362094138826f04c63a5c97f8dc8804722c40ed8e9b00460aac15787f3047a20a2011c8b103b63874065915703b653749de88b10046006c045888103ba076c1bb83751d463acc7478e851d723aa49c2901ea77b22c40ed8d64a70b1cdc3a090270dd64b1412381e8a2af22c4892c1db1d3522c6014822522ae0c344589125235a090a892c8b1224a076c0ee811d054a477632b92709163455c1868859224a455c15391dd111620048bf86870e5a1f3c0ed81dd1c261ffc08e9571054a20142de889f883a1792445c1db03ba384c15381bd060a1cb43e788b1023a55c415285bd11161a1c2f2889ea6c715641d848b1854e06f40ed81dd1c260474ab882a5116216f4445941ca63f40dc17851dd8482076c0ee91251c26455c1539571169e22bc454808929bd22a64548438915f52f445788b1234f557c9ae48a9a34e108420d88a8a34f22c420f88a6a2eb117c9b051578ff6449601481ed107d447ea6d8cfe9abb00fc6ae50778a2a172c9a644cb834a132a77cc67b2a7938fe15d8ef89c3f153418f4dc58cfa5842459c3ad2b65228e0e09076910b06f4acd4113822655a2441c0b3234d21fe20d875e90fb1a1ca5748758b1a5192435c61328a9219627495d082b30564aab485f8b8e556a429c68729e1213600e8225005244922a9c41b0aa51c5e24487168fbb11443ee48458d02500a410ce85041e33f240ec0bd205d191e0de86bf0d86428439787e10c8e0c22404c2252c15200ea8f8f6e8423084470f47fb83ba076c88847f9823e55623b0c6830a96455c93644d19b8a099471f402989a200a441082371025134626880291042447c343876122fe4f2440b476184762072268c0291146206a014c821047600a21d8c68f2af500a64518821223e1fec3fc8029110622bc9b18801046e217c0de93730ec2204429c82ef116500a611c84d1223e00a41d0911f046e2024401888510ca02cc8ef8687238221341d88fc290131a0c43a87f710a614e443582ef05ce202442281491f11214e0ed8e6d1d7208344294875a3be45fc39787bb0ad621361d783bb1b251fe63fd88a31042447c43e887510fe152c34182390ff208dc42691752a79226e7b1888183b6545a41bc0b324f51fee41082370ff5202e71b8e4304ca36fa3fdc89b26c61fec42c88371042447c342953d1102202c98f844d23b92206410911f11024dce2a594ca90a706fc107856b0f7e1f043628733216a451442948379042447c26a84c5005213441779373074a0f1422681830b72077441b91df283e20a241bc8a303ba507c41b5373a6c6228c410911f08de226c9b9885f1106200434291dd2a794dce42c87fb110247748bf53638472208298fc8a323be2042937c1bd2981228e0ee91050caa076c4108659046a068c16f926f0d221a34339823b223e) (ReplayFast.packedGroup 6 0x107455a419f898214620c6cca10a2a069c0c681b1091a067c2498ab9155a2aec06e93bf11d112ce25981a7153112ce1b08367194231a4641448f89c24422201c4c90b6d06b610781e4834f063464d81ad033e307409d8183183e305c246848f08fa0e9c0d38403096603bc08880150cd21b5c2d0865b18551b5e248849306c20da4898466998e2196e88d8ca08b43328488d8cdb17da4a1c62044b3983e30746378c15184a2fa462b8c3d06d24a1a201c18d1936060c60a804b022203bc62c8f8b1941069e0c68c9b035a067c60e813b0306307c2018c150966069c025811101de317a259c18d1936060c07f8403182a304c2468491091e30d413b84070e222ed45db884f1331069e637833f17ee16840c68c9b035a067c09d818301fe12cc0d345a18cb6123424886690bee0df421c41a7867e123c246818d193611fc3118c6f182a12446328be918ae445c0d384e327e22ed45db89990e7a052c3d986d70cfe1682259c48f091a063464d81ad033e04ec0c1847d074e11fc3118c1701de044400a8cdb18de12cc5fc8c7f17ca312a259cc0317ee12cc5f58be1180e2f961078c54896731345f28c47187e015c9f8840720aa1cdc259940c97d72fdc5fa8beb18f6308c9cf8c4897eb4fd487c8737041e1a7c5fa4c1f983a305c60a818d193612342478c63186e32d4610818301de11f408883a7002a012c650911b19b632145fb8c1e995f00dc8579266983b305c09a8c1d18de32ba65acc6f196a09d461b4caf995e09d461950afa15e308a87cc3b925f531be65084e7182e17cc60a852118bd31561b48e0e9853017c66d4c23806e0154107807c88070f8c9ab93590805305e6098c2318de30a413a8c17031a326c60a8c55030603bc8894c3b81de58c260acc3b182a43e28abc36718f943e660982691851305661d8ca101fe09140c68c15193530ee61d8c1c982b55f460a4c3b986609ac0c68c9b271e32ba609cc3b182643e4077818d19360a9c0c19113835a067c8ae50f9a1f2444c6324c3b854e308e0d6819f22ae04f2609cc23187609cc6094c2384de09c4611515f808e04428aec111008e05028abc18d271e326a894d129041144c61ac8beca21309b4884512584fe094288dc491092632c2889c271184943e61338263187532c627c835e98fb101c62492eb25792fde6588bf706ca31f25fec2df05e12fa65fe826b17d132c61b3836317d5323e27d851a98d3124424995ea97eb2fdc5f28bf51893101c8344c1f98fa31249438bf68807123c2488c15080632c460f4c6189c609aca744c0fa65a4122578c2350485130e26184e523b251024c8c2bb15e106360c68c0f089a0f220c6c1ad033e06343e5813a8cc70154434418d8cc613ac0c68c0f089a196c334848f0926012c4c892ab026a17fc08885b7004e133c1d283c4934326744cc841d134126463318493091e063402581ad033e0504088802709d626442db84cf074a303c22683c49323198c2f98ca08cc7196c331844d0c8206349bf818d091a123c4c8934f13392646246848f2729216620f8bb6834f15e42bd857d21f231820c6c44d0cb61234248819f034e19a4247818d177e2ed417282e905de06145828ab716722f140e092a115d621645e182c522464e242fd4859838210742df8858831b12346348c8f05de0b941748b0d157e2d040c682b5146106365a08491177a2afc343860b0382063457981ad0cd24514394871d20e2091415082a522462644822c41d17a1323e1778bca98d311342468491033e069c3118451176e0b941748185160e2ae459d80ff208a1e9c576911318d21244249912726b2123455c8991190612442468c8f176d445e630840718b1444e0d6848d0cd20a9412290710e421c3cafb9571179126461478ca1186e26442f985b4a08b123415a8a2a981f41141778c0e831b17141548247031a0c224c8c991196942ee59084511651303e607848d091e42268448b88932309ac631498d97322644228898ca1132e3c2288b869733114c22f8b98996332c413a8c34982b42246118c1304d63052844d3b518ca09a461d5045981e123c8228ca9a9922622645c6b310d1303e6078ca9075e322a607d375181e31fc1dd8c06981f0ed41db8c0ea08b12344ce848d091e541c5c4501f858a1734ab885ff09f646d4103813f1eb2423a806c25f054931ae22d87f0987331ac61c4fc7a94609d4a4d4f71a5324902791c5212ae2400a091c0e507d9041e083812308253b26835815e9d2f355c6be826b1ad5377e13a8dde9d27184ca1246b78d6e4b1a748c5cb0bf53a2e341856e9c6b02c44544e258d0615348494e2385d6090a40cc023103138860e6813a9c330d5409d4e1789ce16e26eac06927b13726289850d050d36d634191889b33028c8444d138ff60612622c843030922d632a86611efa15da0e2c1c5030922c61c191bc915f031401748ab829606ecb0048a9837e44c2083c4112482173c12e400180020024083489b8336016c84b489380da00ba16dc2db05e1222e33b8539249d22260868fc6910f116cb324881a2be47da434c03500f913f627e954e90b30adca0a87da803b0074b1a4849803a58da07cc01d01f1036600e80d88c37007430d4847803a56ea0aec01d02b9210e00e9206907f0074ab1483b803a549a41cc01d2aed20d600e954a90630074acf482f803a))))) (q (q (q (ReplayFast.packedGroup 6 0xd461a8835326ad555e0ae8444a4d349a44a342dda96e04ea130c2dd01ee0982aa7c2ff024200bc0d980f70549344e0ae8d12a90f117c4bf4ca9a33e427c858941c96bb2e244e7d64d19512706a4389469367115c2298b5c870b271c4e089c913a226cc1c289ceaa1f280ca878a5aaa8f2d64aa38b60aa973074aca82869a93010c6a45549841a3b32aa3c41d16b929ee17e81b293c3278453d5289806e4a22aa2c65d0cde15daa97c069023e0d7a99fc657267d44e625e9138aa570e9421e83c8aa4f02640ae83a4aa3f396c733836719c554561389300aa230e9c3a1550f83da2b62a7bc355005e03ac09e4e539ca639425f4c2ff050e4dd45f48124a9e3387471b8ce31cb6455c7324ffb8afa39ba4dcc9f1143228447fd89b8a9d334d41098e6ca9b727bca5e8a0aa99327bc72e8a0a939b27144f782a913b126fe4e689bf1366274443f89c8a98b2864a5e89f0a987565c1ab93e324e9312e7099597248129ee6258abd057629eaa5fcb5d23be2c42a5dcabd2cb62a62a5acb890fe22c7a92fd25f22bb45741388e0aa963099c1398de4a7ab0da41b393d4a95f37046fb836902e9528e9ba82a0a9374dd48e252598352066c09e500f8a8604ea603c1cb05f641cc86a8c068c3b403cb1492588c33187430c8dc8a933445493a549793d6181c52045e58cfa17925edc67f0cea2f6aa3fcc130b6d4e7e16f8619273d301e27d8c06a8f3052c57c546d8cce19642fd4e3985fa19c44278e38a8cb14cc42354559fb634d41b48f94a8973464a20c3691e81508e32f9422a86f20e42fb504988be52c2091cded1eba3d9c7a0904922a6048aa11c53326e9187e30f9422a84b1a4c2d8541d831a0d7aa0ad0532349504660a90f0a81b2c6c542859d1631500eb129042a7db06341ae53e9804e03229ecd3af145d4f466318202a79f18dc309952f07514f2e32f82d90549313662683a8a70b18dc9c24e318cbe0b641504db980c60822136ce4d1c6209b46dc532d9c964cb46f853c98d122fda9deca9d04113cce14b8670820f41ac0834e398c320a1a2e9d1f90ba60a1a068c18f01a137066e08f331c7239d29dace5706c6397a580cb0115ba2dec3898b7884af095c16f939f8c3a0a1a9cac1cb17e94e3e18084fd21554e1631e8670a6ff37d466a83651bf54dd62ea85d1050d4d6631a8670a6af186c0ae8448a6a71a2411280290bd630ac424534f8a6219c2996c2691e194bb62f585f10ce130de0e18c36a5d709ac6b65287987e03f2940c54b0e3d49fe2c78620a4fb2db4a4b897e9b2b365423e52718cbe19542fc525fa2ba36fa92dc1c30ed949560779108a49f20e4307521f826e04bc0d95207908606ca8fac0ef005d379e2758de6a3b3357c26f8db09f6f3edc97e51bb834606a407e51958d12462626b8640a0af0d5482b48f191e2244415888f8a2e705742235167859642b2084c03b0d9a1aec084515d84de09cc737513189c601049a95063a0c656e2256c2710c5212b2053c03d014d4496335865d0bf5446e29395f08b43168455e51178132025c5f951139cce3f741358f26a0973f747018fcd1b3a3f6c8258e66a2132fa412e4caba0f255c427b851c98b7074c0ea8e1c983332ac62d8c2f0b66306287bc57328f5436629883a48883110426550cf8be64eb285cc1ed0cf60abc857d515061131fe15781ed18fd41d64e689c9137e27144e88341119541be30d84489efb0bf47be86709583101c072857b25da31222d0cac10b41412e0728f249583108420f8ac0a0730b1c34985faa067036c0d94f339b8209d41348f32a06340c413782631bc940c66f682691e0540066b2820d1aed3ea60ad8157005d3e2e2fd8dd58b8e0972546c41b1519344e04c83a2996b54447ec40f982aa03e2650d0ab2531191e15781ed0c8d326e40280dc8273066c09c4c9585fe04740d94c85858a1734344964b0bf6143428988490c1e157c80f4c838cfe06fc03a964e8177072405d81b298ff085ca89914498f756fca9a44698d1a11a42544c79839a31c608f813c98df1394a204c69909a08d2632c2672249318e03380630365317e07d85912605048e2bd812298b302cc2a5920298af09d49044c4d87420e7c29884468b63172c2ff41298bae04a4a139647005e20140ad81b28a2f145c2d84c4b93c226fc55e82b1138506360c68dd489fb063427e4c47831a344a620c18d1f5130fe0c6958c987b0634b194c37831a595a61ac18d2cb91ad60c686b4803b063400e4c33831a581a615c18d2bd930960c693d098430634af74c1f831a531260ec18d2b09305e0c693ce906b063441a4c15831a561a609c18d2afd301e0c6900097f306348b34bf7831a56725fac18d27d92fce0c6904a97db06349f44beb831a433a5f4c18d23e92f960c6925a97c3063492f47fb831a1fea5ddc18d21b108ce0c68232953b063487b4a9b831a41d24d4c18d2171183e0c6860e931b063481c484f831a41ba3e5c18d20651c460c6903081d706340754671831a19c20d9c18d03651b5e0e193e1027919a641c85fa892706346ea835a891b26a44c641a78d2256aa0c6cc95034e32840c684932802320a0d3c48d06c612340d39209186502d60f680b48cb71324260851a8b432a7420e8a9a8967106c5dd449189e612ea246cc790f96063664a8bf3096606340d38abd034e123424881b19572) (ReplayFast.packedGroup 6 0x3d561d98f548e330afc38c81e6aa3b2a74acf4357ab2e0d5a2b8c11f0ba615c433395d32a393c0eb688f02adef012c5fa56f593ba27d415489caade758e4ad756f19456106c513484f90321a3c89185cd0bf64e242c3884eaddf06740d58140ab772064347813f023e425c2e5960f1d2206742c295bb25515bb629495f0add740bc65842ad941a276415689c4a29b066c8a65627ac4e2372b74c35300d95b9e27c93ec9633564458c82b915094e3e1e18bff079133be1068cee836306c455e50e9a24e4e3c87456e589f221b2b71c3df018a46c29f1cedb217e35da74ecbf721d508461088e9c86af4acc1ab93e30a020a8ab6fc5652dbd5b862e5835c9a7b34f473856df818e08d2213d375053d0c8e1918426824b049487556dd807201e2b6dc22521d55b6626e8f76adaf37bc7a28f79091e3c2ab6ad29906fd5b4e27385188b574a641bd45a580965542258c5ab096216928a7c45124e622a43ca818f0efe453a69ec2131a7937c67bd8e4b04ea09ac6f885bb1e195b467b3826b1c8533ce73382131a5d08466798210ad9f15149b046758a9a19d2667ccdd1a4209ac13a8d0324aa333ab66cea11c995b2e63191b0ad93401ca149558ab2b17bc2f49594ad8f05dc63156c58b0618cc70b56c3a086401c20884130a0650a268bc36906c6345aacac60f1826385a093d5f904064a6410281272b29339627c851a8423084467256c1a67a097ab5fc25d20d658fab5ec55d07b13b5ea6083091c4f50e45ec41f398ea07cc1dc8ca490f721ec713826904ea3b5a310c5f118261882b5dc6c521695ae6178861f08fd10ee1e483c308764362b5bcf2b04d239aa863d0c706b95ad65a98451168d2c6e58d8b1708a22c52b49cb6d0fe22c4aaa7d6932a9d541ea83899c816b28ac5768a6b016a2e9ab59c15d2b455ac673183b31cd93fee7fd8e36ad5f131c87d90e8ad5b3e5c1358f10a5e34bc42bb46218c424bb2b55c60511555aa614882d703655a4e013969303655a9e34186771795431e86384fcad4b08d4b51c565294906061a6838f050d05ee0c0817b03655a8610692fa84af0574225415782ae095ab4fc66b0cba17da3b7c76f25315a763339422a67b03cc99e569b8cd619742ff56999ef209ac785565193b2594450653b5a76a39c2aa0c6912a815a5e2e685f69c4f389c7174dc185ae05ec1784dbd9b7a3702b4acdef1c9209a47855693854a056c9bd56918c6a16e2ae8d3ef099e5852220c4412ba129eea50858701ef03dc0798a7b04b55a3e9a783a2ad1b1a1441b568b8a5e14c44d48ef6ad1339447ce8d5aad0f4a5c2c39030ad0b09c4957548d909211faa3ad47518254d3e297934e8f0f52343c356838c2a16e2b40d0d927ba2fdab3fcab922422a2ab3ec5291f6d21d643a80fcacf7390c94b92af1e8159d67c996751f81207690692df0ac22072b3cc6352cc959de5fb93bcaa9700f43fb41298252077470945718ae2552a6a7c0451a9d479e32691e6aceb0eb46d047878f0e19c22eac5d5236959be26384bf0a3559ae2ea85d726ea0e3c1af4d49807e35226a7c03d0082353ab32c65f0caa17dab30c6670cc2164c2ae5309a6120f220cfc4c9033d59764fa8e5d14551f262ae83de8d571f2435592dc980f46dc6034f7d8d1e3df2642c2ff190922ae22988aaa01b04748064d9183363642b27c3b92c9d20d60e18834994314146504b9988ba2e62445c4551115596e3429164ab57163cad54bdb8cfa2f6a05dc3010175499e022926684c3163c13055db86ea576a0acc61702b1595e21a83bd097e0e8c01384c108012a760f58a9ca46f122491b44af807212bab27c5292cd5582e33e91648ceb11749b746318cea18c2a13c5d7284d55360e1954ca4bb4974b05899ca8c7414c1009462a14f429c7ed564d8a525462984d309078559264c88acf05662cfab1bc01917f14a5e92f9296aa5754ac1e14e539ca6399a4b5cb2908be25aaa51d4a303b60a72a4cd4990a3958d6b1a9637056e564450e563793e20ae45935635938e5644543543b8b2250ec85651e38cea478a79ec3671e7958ce7b28f41076a3d8299ec0f70365319e63a836318cd47f699e91fd20b53c6e78d8e6704c63c9a78dce5304c63c441b18f1aac63289c51089dd10fe26eab14c41d1711216642c8bc8ac4b3d04a24c3631e9527fe4a08a0b289227ba389c9ff13ae279450087131385584608f923f0cd6552ab05c4611795581e4ef8a4113a228fc38989ea92cb25944c255f78cea16742ef55efacc22c4a89fc45b227d25964b289870e26257aaf6c9f713e6275c43f89b6a4bb125492e93a2abaf125421c84b3884212ca438c871153157465f086b4a8a7116c22e8978a27f19e489f94528c5719e4315849eab93116c5a055bf8ff2047ca008140ab77186c3f586708ba7174c33855b3907626a26decdbd06c637daad5c2d904b5568e04c839eab3f318c103559d8a220a1aacdc2d9182d213e4278828ab33304c90a5591856a0aec55e4ec19d8234f2ac6c681060d519632f946482530bfc094558797c21002406c1571019561664a8cd92221546626e95190a7955fe70d8d14aafb14ec8284cf384260834679557b83d6081454ecc43153955de9a285af1bb955be7099299181955a63028872aac71a3c2b985ed1ef93dc67b88e12aabb0dfca97813aaab7283c505845f1281)) (q (ReplayFast.packedGroup 6 0x173c8705637a88658dc12c4815804620529bad37505915ab616b82f0ad3f0bfcb4f82c8a6074c0c2649332aa7705f40bb8bbaa18b54ec8628e56a47f0a4c16c8670a0c722bc1ef4f83ad5a394278ec2fd04b13c4e0ae906285b70bc417e82da861f0c3c34d4ec99a163c4c1b28f1c80ef00dc03b42db83660b6c3384d059a4e09ac6824bd59f0641a47534847908e48fa5cfcb9f08ae2f525cdcec904b52e4e5c98b9aaca7283cb298a0aadff2d5c5b5845712fd4fa68478bf527d20442b7ec691286d5bee0cd810a999300e40218cc8ac532e34b148b8493ff27fc501496ba8a625aa9bad3752a4953b61ed83d9018a53b2b63d0f326aa1324837549b946228ac4fa91cd128d080e0f5820318865b1c847466ba1c219aca4d53ff8ad64ffc2f256f99272028c46556f18cee554a787c36906ce3c3ab77c0a3129d5bae7ec96e59f260da469956e19a8e083c76656d18fe2270ab35c45f126d2f6e5ed86790d062f7a457c0c1115d593669b820f1d75592620e8a14a573300c271905125723182af5c82502755496a9282c8abaf05fc09d415982b20962746d6e50a3505fe0bf8179036538ce6828e8d041e38caae9ce511d46083c69155bb862a0c6c7c64b5d96ba52d2090c121054954ee86284e31f4d5466510953b11b1541e55f8451156d45b68b694c0a4d349a451549cf939e541c5ae5501ac46410c16454dd95161fc455c549b823e10542e9c6570ba54e8e0aa8444a4bb49749d14e599cb2349c1078ea68ba7197c33385d2a91716ec12e8119027512ce2598438a8fb028c069516da2da15aaa32c0a32c25513e01f8d5aa897197c333866b0ba503de07b825ca7bf495c80396de90b3495c8d296de896712cc42c45d18b6e14842e882a48e03297c48a8ae3171a2e2c3808a12a08b2ef48228bcaa7af456c8038378a63324c405189aaa3f3200487a4bc9979214f28f2c4bd098e13249c3949aa0c7186c2254985a8a2513c55e495f927e028c46842b192be0ac44c24d1f9a3e4f7c1434b91973a107c5c8504f80424afa7a6c18d0366124c060802e9e874dd483c4f3dab164a3a722cfdb2322399a6f8c0ef182d35d60de91e49a3b48a444648a19e8a228468e4d1b8a523b6a667cd1b199e3d0a69ec5c92dc1345e34788191efa305a68ac5291631333e1b28f4c8c57116c3154be98a5230425e4d04f065501a66678be900d208ec94c8d751792360469e8a06979335d40348be90476345411f8ccf03d6310c86a914d1a2e2f226bac0691ec5345e0e68c9527a13456347963921c62fdcabd4cf384764a624dac2b113692fa603496f317d13076a3e91d097d346b40348be9183a01a47ec4ccf80d20e0260ec23f04760e045e44be980d23dbc67a83812cc5285e50c89f11286285c22987f080d346b40344b1989be4c648284a1f982a0fea4f4ce3304ce39624dcd6f1140d213e77f8e4104d63d22108c9c713d2250c50f86d11431049e68b8f3d1a2901a603490d5027e5bbc4dc850f0a1256ec09385a5199d049e0348a07027e049c4dc884f0a1208ec102821093732fa4093813f00d208fc11d8c1d0b4a2c6443684f913c226e4afc801506b92c666798a06941b2c644f789c5056e28325f4cf5f024f5bbc09f90d500d208fc11d81271792143c28495bb0b4a2fa4667c86d06ba5b9c00a8021038604425f4c069027e049c11d823f17921424427820529ba281a5e4d6632c9257e4aeb949105762f22093c13f00d216940938509047604fc427820500d2512ca708a06824f04fc03485a500d208eca2596630872049ca704acd89be418c0f2489f86ba57ac032838f205d01a611f823b0a22145409f889f00d2452456689e12c6a57e49ec90a680d308fc28a889f183a04fc11d8069009626e2034c069047e145444f8c1d027e144411d881906f64a644f0811d22220a8cb3580ef29152b3611d95d2947f28fc4fd82b713a101a609f851117d245242888515113e2fa46678573047e08ec40c837b25323e140348acc999f08fc11d95f913c12fa611f8515113e2fa460ecf5913c12fa61e1813f0476012c44f8515047e26e64f08111023a008407791b10539227e09f85150a2208fc5f489b9183a45241c1824106f60cfc6679633143228744f888d50d02451439687310f9e1d8c9eb8a11069628542df889e999f1134a8d9500983b26e45f496ef027e145428885730aea206466783711ebe30749ec4ccf87920e9c4dc8be90a2a0d841de8df127b20d844dc83bd074e2fa428896ef229a435428a85730aea08ec40c856924b657e4b6891f90ba648542918ccf139526e65f4914d027e14441b08573047e08ec8178e45229215a46ba89b91e8259347b24e4597d21454288857310320f0c1b88f5f28ca4f625f4c13f0a2208ec2b48be92a3245241b0837b2c664a64722551997d2142c11d83c92a3200848d894e0aa3304fc02581111eb2546260ec11f2c22498460e839321fd2fa609f823b17d24b8cae94be997d208ec1de95d386f64a64a704be98ae6142c288857504762064ae98be91eb214ccb68c50b0a222064417861b08fd574e285823b2a330814a704893813620944495465a8ca48faa11c3bb1aed3a0626f90588a7714ec0f24069a8460a8c0d480692dd5391667b8cfb2c9a55fa6f8cf4325f63912667cdf1199e5464b388e4099f738a4740820f19f5) (q (ReplayFast.packedGroup 6 0x22490693fb28ee132493a4129825234941ae443984a60a9c0448085010210e497a89bf0346205440682f10d12217c93a89fd198e20741e4838f0c7e13b4a1b481d83462074b8284bf0f9127f64fe83c913ff1134b4949fd82ba5accb7f8be6937f094c0e4812f206510e6129823901120b244df8e4f102a203417895b108723f624dfc253059207244fe45a19e5a09ac7f4440b9b3a444c72242538392094c201d4b70281094e0e48ca9047a08e4a5b813b04a6012cade948f216612f4262919f0926567c64d80ef01e254042018fd91a0e102c87792f529be26fa205d52523ba1682129d19f03925bac11c8ca904a643bc9e88403a9be281a129c23d0592072406e80b921625bac12082391952094c20190cb06b60f243f7924114b5094e11e82c90392037405b919f216232a4b75881529de52dc09d8239019613b420583a707920f0c21d89ff2a024f545fe828f04a600c47db8a06a7ab5bac11c8ca9039256c431e8439140e547476049ffa62a4f52205c1c921625bac1208239047a32a4153943b2a0227fcad8958b251e102a4ffd6eb048227faa1dc4ed047a0b248cf8ca92dd62054a7781c9296e04ec11c80cb01e236ac01893d5051e42b4173958b251e3edc50153d585923dc487984c9099e567c9ba4ca986fe08e494c94b70392037405c90b1070204ec02580b723ea33348cf823d02220b24078962f2a0232a4a5284bd09924f5497696790b714f56b32920f17f94d660a0932f8be6100c8455275823e39fcb0751ff8bfa592c2dc4d818a3e196c2f484e70bde385ca3d935889fb13f41ae4ccd9c2649d41af4a5b94b636024ffc9ff0872333452d4fb7a23e4b94a7f85291f6e47fc1659608a21f2a645458ab9156a106c72e4e4fa08650ec7b84d258992336493a4d059c9e4f5468245e5a21e17925b0cb610791154e5158a2113ea26ec5138a0729f21a1c2a94b61a70a11fa5afc2131a49296e5b08a5b16222d7c4bd854d05765cba956d2ad056a0aac567531fa63e281a5aec1a509964e1430983a916b93f1e04987049e771334262851a9cff07243f695869c2b3f1c79d8e7f04d23852974ce511a464ba47515041a65e4102a62c9c322022742a47c4eb2b795136a47947a88172d5c5be8b8b170a102c5c6531fac6228aa201c4bd0805110e30984429e6708bc799530f8582444483c858b2b094ae61b28df89a275bac95f886c903b4b7c40e84c7099a344a942cd3719c609ac6844ff3adba00e49874d059a16393c6828ce104d60d8c7dc4f6f8a3e27847b74a498a3e3d8a129c1dd04a62012405d031101527f606d8c948ceb29248ef893f136e27f433a89f09d4b08347524fa1887a568a6d5c1c9226e36ac06e4d81940628546c049b3a97e25ec4d98b5a9b6309ac95c4bfb89f232a250eca1d298a592450c4be79f0a52fa5f1cbe717f61fdc5f14dab900a5bac40a4d89a34a08d4b6f94948ebf1d7ca6443b59f4236246d883b51b553e867d08fa5076e3fca7d0c3bb07723e827b9d65313893cd62fe813d023e04744f092971edd3b1e7638f729a574a1498f4d079a563cd2670cd0719c134aea2683671a553cd67f78f351ce12b1654987f115895cc65ce960b17013fe67fc826b1e6d5c9e3dd960a951b1fc454655ed9352147aa26d44d1a8d34ae72f8fbb04d63c7a683cd0704d634aa7facfef1e6b09ac7984e779cee3fd41358f34951b2a345424a49929a26f44fd97271479256e5248a91158a5c9c4ad475f8ebe3974af6475f937a28cc4ef875f14455cbe0dc8d84ae5b351c66a827519d1026e1de809aa8b7381c735945b1fcd285650e841f14295cae1048c689d8f39dc1068ec69edf16847b7480d82b62032b94c11d02755c9e2a694caaa9f0bfcaa7566bacd624c2b92c9c323be27422d5d1b70b5520be417952ca92723fc4808451120d41268249492ae47021c01757219ba60ee46a556bd874e120a083d241020d57261a596bca1772cecae48b1e889f42ec22d844ea213356c6d282751aa13c7678e91089c334e7c1784d43a52e09c413393871c6d34367a4826b1dfd339e6738d4304d63432068c0d11f1130ae0418e189233246420e8916935b212441c8c2a889f42ec2278b4a891b2e64246898f135a11544d3571f83863862b8eca870fe22a9aacdccb106f54f3e7b18d33042639aa8ddc235237631a21a6c34d0f914ce635993388cdb423c8e2866c973f0e9c9e74b9997322e7aa7dc65529f5055e0158156869f03141a74bdb892a2f6a2d8c6910b6147d60ee91f486870c6c1a14c4d874e313230ec4c10c3948de17b9236a8c7518c95954fb8cc2566a57acaf529f54e5617d9394ae37151c2a484baaa0f541c55c57198b9e43fab63d6c7098243ca988cf91262239a2872c091258e43941105717815622a2a0ed60521ba0df4926941cae2b52b41fd84011c2608b45f057138256020c41ac83504855c460438083005d512e32b944aae1f3f647b185dd1fcd515e0df9456ae1b213412148ef85760acc477570ba67a0962a42c71524752e7ea428b9ea66b4cd46965709a156449c11a4561869a15841ec415182a2026a663d02f07b615841ae4cb9997632e413a8cc6ae0f017c69457058346344c1ed54ed87ba4a64a7657038aba40ba75ecebd007601046ad4ebd9b7e00f46a84dcf9b9e3b143ec8ebcad8f4d540aa96c6ae03) (ReplayFast.packedGroup 6 0x49ba2b6c6770a7215b22d0d08d0e621b143b1940701a90f061c683c124621584198861a8acf566c1c0455388760f0c84286708a8352342f485ef269d145e294822289db00fc9c691f0898b5b0c8f6841088ab353c6a44439a972387a205c4e70a2d100e1c191788673035c05583de85fb19c41498c3e85bb00dc9d0429d8032008404541c980b603220e3c98702ae25ea0e2c297040906ae02580b882af118422a898082535a7415240bb8c9e501205cc4e9067102de7038fe704ea39aa04dc53927fd02262e5920e810b32f425a8d1081033a4c86c864080f3090403c80811886026c05b808500de022409a92c1192202e427380db0cb6548470b87f908ee13b205ccc912d3630e42da84772cc502de04082fd05fe026c92182fb048202140448135224a147c4f08cb318a631b455e826b184d026e04081ab039204f417f82fb0592026c2f98c9c813702040d581c9027a04ec17f82fb0592176404481af04825a7c32d840a810b427c040c0790172026c12081c71e76201c04080bb016e2fcc0e48c950eda021428f91bf047204a205bc079039206a405b80dd900204f205dc0790482026c0e38f3b0172201c042851f039204d409782c5038a06cc05d93b9100a5134a0089a90ff2055a05cc2410136071c79d81c9017203720e3c1c90112037440c80b8827305dc38840f995762afc29c8aa0817301e405b80b9100246e206dc19f242902f68ef8a86813704e403c809b02ee036c5f9409b827202040e48079010a03e404480bd067648742628807188a036c04d94f6817b04e406d8081039201e407c808905ca08e411e82ef038e16d4aff82072ae25c2c09e811f25be32d405e41c781f204e404480790392090409e81c70bfa046408f811d1ede0964a0f40f9827202040e48079010a04bc04480db061a06cc40380f9099a131440a950106764b7c65a413982720b7403c81c9053a043c08690b128ee326a09cc2dd00f2072406e94b7016e02e4201813923f2043c2629023266e2052201c07905ba0a74087810d111213148118daa85bb0b741bf833f00f20a74086810f25ea072485880dd193645340148023054e0b1c40d8817102630748a242dd85ba072420142dd80f20a74096810f021a0dfc0e490b101ba326c05c81db03ba0c3466682c8853b072416e4157ab5621d203cc1c9048201e432e8c43192240d414e815700de0224955851f0872449427395210ff213b64dc84ed18ce083472944ed93720bfc18082fb099510e6120829d02ae022428f85d900f2196c0d782ff039204d42f9840b81ee306214ecc9d00f1055e0e4909d00f308e403c4129abb6196c28f92ab01ee3604a368c7b017a36f455a8a7f148e2ae443f8aac817b202c54c40798252072414e92ab00f2169416e407982520a7495581c9296e05040948241053a13a4955823d039252dc09d804b0eae423c8d88111005610e42f682a70252143497a829d2556072427494b70276012c088802b211e46c4b7b80bd01e21d5c8a483a704824d6411e837106c2055c1788623107e5584307844d0a8a159c29182410196102ca788079158a256c9b791df12ad01e694285a1299e00dc26f8541239e01e221ccef726e90a7611e8129053a10e48db82410112147cab892f51e76196c04280db24ea576c6c0806f28da31ec2a992ad099658947af443982520a748db82410112147cab892f51e76196c042808103920a9c09a812f1cc217b42fa85f301b61fb40d980f724ea2034aed82f10872527c63d8099254e1134a0f94dc88733cecb37944d2a4e2d845ae429d8392100c14e8129048259bc0e490b101ba5134af680b7017210ec9a3962b10da3e145ab429d847a0724094837b053a52dc09d85f50bda13e41208bfb2a0203c421c83c329ae30d221cc24102520dec14e81c901ba42c497a85ed016e144c27c85f50f0e52dc09d8bfb2a0203c40888031003643bc835908b0b563e148cf81430a2613e41b0824101964e7c1788623107e183cab09197089a148c33a92e920aa39ca14ec1c902520dec2d580dd039252dc09d908f059203fc1208ef7033e13e415380b7017a32c42b38ccd2a02591c2eb9427048a52b48368673053a56c48ce9309089a58547c2958308722af45558a872b1a21cc396864b286910e613c870f0e1a1cb43f187cd060e2c9c59490e70c96177a14ec24105ce1a6a094c2390251094e14e85d5238904a609482530112021404081c9087208f427685fd258232d406d959317ea592c09e95ff023e0d72276c25301b6094c09481c9010a2fd409e811d13c202241208a48887308f41298089025210e42fe92c1039202144df8bf5027a047453d90e303420b7c09481c904a602145fa813d023217f40448815010253dc08f931325ea0bc431f83c90fde44ac4d94439847a04a40e48253010a26fc5fa8089010213b440a843929ed13b60e4813d023a022403785b52b6213b221cc089039204f408e8119034201bc21c921d1e6a026c8ce443995965b5c12c82e7087126fe06d82528253094c0448129067613ac26284c1025e04d44df81a31cfe516a40ec481233913b650384cb962629745b68c7f15b510e65038b1314ba25fc5b98adb037242e2094c23d039208e4129812f011202140408439196a036c94c81b302520b24ac984ed1032203417886892cf2483c41884ca89db)))) (q (q (ReplayFast.packedGroup 6 0x19bc84f819c834b138c13a8ea4833b30bc18082fb194a090c2b48be3188619bc5f7820f1812508437287ab006e137c32e81f3033a4b4c0f983a7077a416c643419d9812508437486bb033a069464b818525de0eec4a183a72636313a5f1c65d0b4a07ca351c31901261a8a337d2ab03e5197632e8ca506c2310c5328c2e8cbb07cc5f783772a8a2b1a17fc3bd1e7507de0fb93f283e701e40f9866f0cba15dc98e41f3958e32940f98529189d07ce63a8be303e632442b48c2f008a4c8417f8047143e2c645e48f1b026a319a5f1c3b918110bfe0f98c9118ea30bc27280452642310c17f806920aa433c9d685d9101a2f8a82fc529179107ce63a81fd00f207cc98e8569194a2fa4627505586d22fba820d2e72d95049627d8124a07f2fb42ff43db915e0f6a819c5872c3940561d9905a9caf00d472b4fef81ca4102385c0e30e153f065ed849e9f6f06e49944f6f9f8a3fa41d98da49eaf137440a4f55826e40d273fd2b919a50dce03083730115124618b84908db70be436d90809953012465444afa216483a0b4c09109ba0c54294816902ca00cc82a8bc90fa212bc33b8737019a409c9f9854d0ade1efc0ca80e100a6489a727c3671c9d318614794a08c033ebc64d8da1074e18048a18e0707763f7c80c801900925754b0b8d331cd60d847e884df01ca43444068e7f04d23adc7b190a9096918066d083bb19360e9c7f38f551c0e012c7ab806f1fbe4524b2b8e6b1fa2318437086e70ece1ecc3004c6189b64e040f493cf29be09ac33a84b48c03060c3ab84b507de18046304f579f5e34cc1b995309eab3d541dd8c9b1fbe3f4421a8e6b295a3c9407184b49eab03947928e6a9e77595c3a180170032574279ac05725193b5e04b88af07413a960209131207a4ce43744e7f84de084c81e420b84fa082a72bc0e30afa4dc20fbc6fb03ed393e9a0827529c50006000928895d31ba4020827515d1326e64d8da08883069422044d5899e1352722d32124a931b618d8c6c9c3f072c98747fd8cce1ff26dcc0632b4136ae06095649b13056c16f46658cca53ea1a2c1c100f2515a1a1c345068536068a28ed69a93139caca4d4785fe5c525e4c4dd17911876275947e8883065c22044d589aa1872266c4cd23c934960df9273242210be3028451085d3446ae6922b071e512c288933e9a0f063c7c44d038096405220ad65113890cb639b832c86b71054209850106b531160e18c44998f035c3638e8a997b3a9472b4cb38d1e4bc25d1d50701792ca659486850cf62e8a594cb250cee2ca2367c2751f4d040e01d832b0e821b3c276800d020532c61d991fc9953017c0454c9d84c63cba0acc48308fe0ef48358b9b02be056264dc3b31f8101b60368fa898ff06a41508db898f74694b6f953f1b1131b60ec9306853f449c14f46118abe18425ddd10d1dee109a581c68f0bf52b1e18082fb152b01e412145078a0e0a1a4abca9505de255a562c2eb157d205601f9224820f041c1ff47a7800a44cc9584621970e2c0c57187a717090a5603c95ce835f0bbc3f681c3243657fc0d790fb052a57920d7c7ed058e01e4121931d035e0bbcb0695ff05ca070c90d92cb2dbe188440a955d1087070c40c8087010604bc0bd8c44902b20640d491b9018602fc40a97228c430b940e188191bce50740438083025e31140bd823125da10dc31040bd817a2a9a3f6c1c3027a04fc0d785fd2c72486c40c808703520ba4421882527ae31b480c41af80f2070c3f685f3027a143490d9429035e0ba41218a7b2dbe202c40995228fdb1fb4af2813f0a860b1c03c824305de070c0d7921b05ca5814b8585ed054e579c289881927c248a422686610ffe164cb218c1f08de507c56297252e3a39cc29c8ac70fe22a523f6c1af0386486c8ad87ed28da0ba4421c07915e11fb603c8819010e020c42181c3025e4c740d941af80f2496416381af018e090a0d7c1c3034606bc8dc8bbb00f2206404382e5243649641638c7b005e06a41ba95590bea143428980c9046226a430d87ec98f702fc1214c6d877a4f82629c0870a3530e61de8816986b248c8ef88fc984f416c04992c88ebf26e43af4c1da0063e2a60cc2452245303e690826b1a05303601e92fc97f714a482f90588e1715f40ec81f10dbe1c2c9db4be79eca3d546bb4b6180f210041fd90ff053a49320e2c65f0cae2a740e247fd8cae0a4c78e42c38d260b0c3fe4b5d8af6169a565c67f084201d48eb47cda1c658e4b3b438b83d21ba435d86e1205200f4293809307164644054842b26ed066e0cd81a90f99243e65a93fb2dd5174e7ab8fd68823174c208490b9222242c20e890e956b46b42594aad801240fa53fc027002e31a2532c4df1019296e034851e949309cc60741e789c600dc138821303cd287e03c83752a65281e37c93f293fb015c16e408b80f2022a4dfcd471f4e0da47f74987859230344bdd0ad1c25256e32b86972a49227e63195809113584c93746118c2214ca43fc069048521d6a97837e9037137c7f2481787b240bc1b991b8902b04349fc4813a55a5bd2406c055041e0b7229dc4df0a75201e2748c8e900b131c25f921723111fb650f928688ab115419747e3807a4b849c047cd808e04f2386c54b0a9a299233ac4c1097a4e92325c8190aea13a41b884f9182a0a1c9a7840f06ba227c97b45d5aabe) (ReplayFast.packedGroup 6 0x299c220895328fa588452f8ad714d1044e39787bb0e5a1c5437980750d0a15ac93d856f0432085c26f8191015a193c29281df0516044c12581f085f70a2452e807911c2031417682c7149e26ec39886c51106298c39787bb0a8a156418f8a6c85db031417682e905d60b844a98a71148e293436891bf14d50bb652782fb14e219ec03c88e1037a0a2452e89bb00ea031419082ed06121cb43988a470de61b1410b888303d6298cab8833928da0f3c216813f0b4a21fa216c29d04ba09b40239534879f196c2e38b02867317a470b84e70bde160cae3867085db293c17689ba864301e406296390642195c98b432180f203149a6824285f7031403c868905f658e498b42fb818a1a2403c88e1149e06f41448a5d137600a4523901f056a292c182872d0e621c54362888314c60bec2fd8831131a20ec12142fb818a172c533948924b50bb615a8a46851301e414480c5237e29ac12182e905d60b844a98a711596291a144c28914e20314347851500f223849b1933f0aee298c2ff855701660a9c16382c51376081452794d906410a2606280290a2a217cabb40c5818a0bec0628289235a29aa144c28905da297c63587f114e21174177895285db031419c83a7051201e48a287310ec61cb43e789bb14de1a042b4836111c200a43f88e5d089a1074533911d1a22298c059883700de0f141c183cf079a193c2a7833f258649043a282050f56177cadc8e728513031414482fa818b031454a4289a50229ba062c1d114da0ce4537881f104601e44708a6b037e26ec91282a705824e0c5258a4714ce0a24531922b0cce0312144c5c105ee06fc242867d0a961d84b059159277e40b401987b90f7e01c438a87cf0ec6044c2ef95f722f2167c2cc8093085a14ac0f886a905121832062c2c1223a081408f82ed018a020cb7442ed869649842e7811f14d6072c536802918ea04ec037808705da30bc20042ed87c601e447081bf17c20fd40558a691152114c8a7895305da29c263ac029026a43fc0788dab18ea00ba912ca6f14da26ec03c88e1037e072c19c8029148e0ae49c18a67023e425c09e806f01064564531922b0696199c9309289222e0362565c6d114990ce603c88e10672298c0598a5d14de4894535807911c206fc56589baa44b29bc19c9224a50f06349a3522580f207448d68a4f2502489219cca6f14ba0ce42108a6b235a01e49438242a513047c2098d9107c14a1e5378a5d067210840e88a6a86732974537807911c24a1c53581bf067229b44dd80bb0572291a19cc559250e29ac52e807911c229bc33f926b0f361b0c0df89bb00ea320c19f8338a50f4a1c8d68a6ca50f4a1c0e88a4ea50f01e44708a6f0baa4a0615d89baa4eb1514a655263805e0fd48b946218c422a8292dc2e71499495655d941917993e064a38a2b13ea3e04518524f8be6036c2b980db247f1a2c56352318a3a18d45f6421b84d2086a8c7c5f30a3d377e26f918f03c909b61368ddf1c1609a47974ddf84d6377a726c4df1c9948a60a482d29c9b136c7265225949e29b4531936511c12d9654c8adb16e22c4c5b28b6b16de2bfc2e086812501487e516951913e9359e6b38d78997b32f47a24eb99aca0ee475c4ecbaa2e3d8a73dce7b041a3b2a6b3cd5f041a359a81fd21f207e357c1dc8e7aa43f3ddc1dc8d78a07f08346b383b91d9506760ce903ea423067490f4843833a210a88bc19d222d481e0ce953a8c9706743254541833a15022a9c19d0aa510460ce84108f9b06743e6489f833a227a17ec19d05f913f60ce84fca3fb0674b544139833a04e28fcc19d2ded47b60ce95d69e67067479951e5833a5c2a8eec19d247d475e0ce95eca39f0674b1b417f833a05fa8e3c19d27d137c60ce8df09e9b06747a6461d833a18728cfc19d2a39431e0ce90c68ae306742b84d49833a35228cbc19d282146460ce96c0a2670674b73512b833a5a3a892c19d267905ee0ce817aa1df0674b454787833a1e1a873c19d269d433e0ce9474a1730674b3b50b3833a56ca858c19d29ed427e0ce9384a13b06749f6508d833a4ef2840c19d25d941560ce93d0a04b067492d4f3b833a493a631c19d18c5124e0ce8492831b06740c64c47833a311a620c19d188130fe0ce8c3e986f067461b46b5833a1ad2619c19d186530860ce8c20983f067460f4c17833a305a60ac19d1829304e0ce8c1297f306745fc4bf5833a2fd23b6c19d0ed92fce0ce8bf297db06745f64beb833a2faa5f0c19d17c11fee0ce87fa935306744d4460f833a183a4c6c19d13191f2e0ce87ca8e23067438840eb833a03aa338c19d0ce106ce0ce81b29e3708bca844441833a588c2e5844124b53a968df847e978b4d4493193931789279e17089e69d1b098c1378de89bc309bc6f04d17802e4092652c0470ead095689182c50b9a1a44aba85fb2a82095470b45a1837a152c05985a124dd325e74696ea99233a7c5078a0308b6282a643c19d0ae6345a63ac04b06f502ee05d91c698cf06dc0dc807911f5313e0ce81c3240d310e94b92cb101530be6d5802e8d6f489c35b437380920dca604c38d07c106060c0970297df2a1c5548a9f2d1a239a081c3b702d6040a5f1c55924ae5b8a563c19d2b31250e27484f906e2146a337c4e90e85197611791b0860313a41e442fb847e293a0f9c6e70f662d720cecac72a8a)) (q (ReplayFast.packedGroup 6 0x480c82d4347a0764b6a00dc34718160cdc63b8c1b06b6006c64c816b069e57546058c9902d60d3c19b848b090e0e1c1a895cb13290d466058c9902d61224115835113150e1e0b58485131e0d461dd8ca6869f0cdc275848b090e1224242834f06660e1c4cb8811134e26941c6835123950e1e2458489132608ac4cc434f8916121c242897d130647844c0401b983600ec19b848b00360e9c1de8c89194e0c6404983870eb21af4375834f258230c45f881d303d2508496d956b020201c4009434f891612141f48ba7077a0cdc275834f06960f6420c88190b0a15721a7c3bd069e1584199833709d6121c244848517a6229c78985850aba30e21f4c4870912119c1f4822b17690fa624584871749006e19b84eb18364064aea80190036324cad28c8d0b0a0bfcb1e9313191257241f495dd1bcd0fa6245848517020ecc653435b9926306c6058337090e12141ad8c992b4a323417f8de71912329c238847908ee0ecc5cb435b86b62fc49558c9e86b71134037954c868f302c19b834718ee523c1b88c9e868f320463b8c9f066e450c1d3804b090e4aac5f883470e8e1d1435387910ea60e1c64483bd19320d6c0b18d030eae32341f78c5c86b7121c242846481d315fc07483f0868f122c2448346866f302c6568ca7066e326420987910f5a3e8c6284337995a329c61883e918ee00fc26d83b9065e1d04375840f19120cdc64681e904d60d6a1f4c337191a0bfc6448c3109164cc43ac86eb0d7a0ecc19b8c8d007a4d0496d844118350cde2168c7708d632242548c9919260fa43b48779077a1224242833706c2108a254c3bb0ed511ae24593310eaa1a9c1f4442d807e10b2220c1631a0510b61dc87d688270eecad3440f981631dc27083b687ef1cf40b595b6876f0eb41c3875126d10d766058c99076e31da1add31518b90d663488e90867300fc190c4dd19810c7e75c8ea285f7021c041880120ad0bb69d4822f13510a2e72083b91c9507c61ae83d50ed903e612c92f304b503760728fd080cb5b7c54a405babd2019408f805b02f6467202dc0dd00ca2064260805b099e19aa02dc1c30346019408f85cf082e06341748079235a206441a806507ee0ba402d91ad00f2579c043970c81bb01940e180dd030643fcaef84a881bb016c032822b05d2070c03c95e718f2020ca808401004e032417496431a8e0b22032d1bf00f2468c23b919d00b646b41748065030603e406e82e503860a2414582a710860194121822d2dbe02fc0f8839f1edd0a2e09e81a9023a47944f0826c83e349540f88b3f16162f0c5e88bab0a7218ba0f8c59d295607c45a040dd85d201e402d91ad03860374aaa828b021a043c176970d02710bb68d1805b235a0ba406e95552c6a0a2c17682e51eb21882176c07910325c4a145c2e910320a24041808718890a268bd95e484ab005400f8c2a81bb11dc0c1844d05ca0ba48d1828922060a9c06e82550c410a2623b844d23460ba408e91bf13c203720f8cbcf0b422eb20bfc041274d05e60de953881bb560c06e40f9835e16d2032ca8b15422afc55b88e901f235d202dc05b235a590c28f405b85d2019402d812f233a05ec03c904d026a0a9c235817900de468c8d68243018e0e7cb218f85219602dc5f740dd970e2e3cab48b1e80b701940e180dd0352016c09e810f01150376032919d02fe03740e1813d03e20a24906811d05d20b948d681792c860a2c28f8cb485174674235964316c90a260e18065233a05fc06e813d023a01e48d681d127be090a0bfc819002a007c08d817f20ad037640c810f0256313a060c1c3103206a402d80c101b905e603291a3243901968d0846b051201940bc91a3051654c417d82ed10950bee8d1828b2a6201940e1831f02810a2e0328179038611ac14591a32bca437408d8d13066a4b4c19b84bd213a3ed41b38d3880cb2da417d8b7108ee2dcc2358b6b0c0a019403c8909037a0c0c2268a0d2b16478a17dc06500f224240de847716e60b9412a8aff15b64a8454c4179a37e05e4032847700f22dc45b98b6912123f2c54c4179a346070c17d81792a620c8489996ea8643468c17d953110d90bee0e1846b0516468caf2811b0672344a032c46b2346070c03282fb2bce0a2c1908339a5a60cdc7f5432183a20becaf395e516260c7e08d8d1285f701940e891a3038654c417d81f10282046c68990a716210bee235831f05f60bb218fd1a32a6201940e884772c8621b42da940d1fb901960e8806485db070c40c812d021a043c0bc817f115e06341ac428ba6aa46e460f428983860bec176406588d60194144811f082e4984b8c95e680cb11ac23b81c30516524434882e5218e018408d806523d90a2e145950108d60bec8e98079063e1a4414e86b4863f103c23582fb063e4fec8d181c3051652b403c904d16c25494267929907460f7218fc46b0386206425e84c709922d8433542fb823e20640e195e523da0434087817900ca22bc7a6835b099243fa176c11f0826105c2e78b60851707c4144d1bf2921092e81f8cbc83e311ac40c81c3023e425c63c810d021e308444d88af06b643fc26485cf28d10316062807911c20bb415382c7149e06f4182828914ba01e447080c505da26ec03a8a47058a292c1638a4f054e208c398879d0d8a220c53182fb022629b4347882d235a29ac72e86870836) (q (ReplayFast.packedGroup 6 0xa742878509103243dc11d91b72ae202d47be8dd5273d02d628790f700f208ec8db95710d1e0a7461991bf047e23bc9558509103202d42f4860d0c1e3e141e182f10dae202c22680bc816b01e411d91b72ae246fc28790f7047e23bc92c829d25561a3c40c806f2cd219a458183cf1d2214ccac987c9070643c4409931f016a132c825951b0836048a47bc57301e923be03c829d008e022c9038110855f29f41578a8491c31c5c78148dd91ba011401e8d8291bb513c72843ed8af6101c1f648b380f2248a1afc35f1806337c0198d58914f229c6c3803d1ca9229e0228d5c903f22bc017881f205d21feae383de909712f426485c923fd212603c9534906b01e420795ce904713ac2c384128ed706f418287310d8a42d439a8a448077353c6ac803b1b750c863b58320903f02640d9481d80b62072408c79d24e51f9e33d87e70ddd2016303924487b7052492243d987b20f6c077966083e707cc89847ff8bfa1fae955813e8faf0acc9c14561823e158420b47ada8463d923d2c587019216e23d1c4e304e2177495d81e68f230d8c9d9915324cd1e3608e93fc8f17072c2c0925914f51e1e04180871f511de61a28da912e91dae15387171c7503ce40c87ff01e51da6afd912c8ec31a443e64127824e333a3acd4f31db23d1c85f8d72824f0d8495f81268eab303c66e417d82ee05f40d94753871a57323a8c04519911d1e021804128151d165438aab2ad22a9222cc6810cf62f7a22bd1fd23210b6633882d9182d071e9ed8a2a82af055c0e3845908ae2d8a0abcb5b02ae2dda39ccbdb09411c5e1388c9c8d5b589c47786ac895b12b47af41998d1e15dc2ab933f2a5a430c9a2838106fe406427591431bce005400b8ddd0f0e32cc2c394732c1e4cec0d08199030a2ff236dc1bf198d1b664e189d3119655cc4e446ad91ba241415788f68d4f35446f983b91c11194e1e18f85131119469929058801340f437480091915192631d8c128c730d7489c462f8afa0114b3646218bd60d742d685af0ffd18362f490e701e90d7e01f8039008a32ea14fd05306be140414f45f99d66083473345c78c6618e433845b785561c5a2d0c1bf0175167e0e5811f058e42dcadf94248b0b065c39c4581839604749d8405989e601622bfc7950f361c74361877505a9158603c8819023e425c870813d00c2413406c454f8bf249c42e6957a8a570d742da45259f4a0da46a2451ba58217f227eccc306ce363a256cfdb1cce3f5c6978fcd1fba00dc25644a99fb6399caf88d9c8917551c5c8841b08422e52016c26300591226338861b2255121e6858f0f1d9112161f78d8a88ef00dca6944639a6e18a469a44419e3a477460b4351839a325212dc3b9093907762c1858117d5072691f85b48207138419740f38aba0722064c4630b0e0b9c12f80f30042009c12d82eb0882336431d863503ba040c33394eb054603241c0921518824cba064c07901924842081c58705ce097c013825b0c7e599c9c482eb088218ec31a81dd17ee0d741a882fd100a0a6c8a594ef06c20f1c1d4963514263b1c6b38cbd020637ba220c079088216bc31d863508ee2fdc2c381dd0ffe1fac711444188ee161c220835d05260b9c9c4825f00f20a7409f4441890a161c03c85b708c6161c66c863f0c7618d427383ff206e0b9c2c3825f004e008414e844109fa4cdc1e383a916ad121682182e7215911de17392ca88c718fc2c381dd09d60b9c12f825b2cce006401385b72032118c1e244718b9a3102235c4e717da146a232ca9d040d118e31d863517ee20c4b4044418b0e077495393dd09d61572064c2fd0462090c2ac80c8885b0a6c2818209084700846194419a022559a209c8190fd5103e11280290ffd08ce11995248037006c36d4169803605a21fbc01b21a50fc600d902c87df006c9514195803606521f5c01b0d590fa600d86d8876f006c329438780361e921c2c01b0f450d7631d86350ce10d6e024901886a32634563434f821e313a119c233233d0cde8ad900e866b318c10443219eea391c1358f08835b2db4a438b728317310c765838481eb139c609828681d300dc0d6402ba04a043c457401b98160cdc0158c1b01ea329c1a78321003631740ee90030b0e17340c58c9f0bde439c1ad401b8642302c653818b194e0cdc0158c1b01ea006c6058c01191a03a4353873d0fd10c8600d8ca709ba03d40158c1b181600fc19b832111661cdc644876706a23174074833486b717bc70b96c517da21221a8cca71816006c01f83210e6e409c0158c1b066e4e2416592c518a10d3e07a90cb066d0cd66008c8c81eb329c00d8325079232641ae8c0b066e121c24287e90e7a1e442318623171255542da402b9816006c01f8487090a329c1dc802b19320fdc993402b993e0cdc2738335191a302c00d8ca7077213742c2848b090e0edc6449617260a10d401580f5214a2e1c1c7944b050e13e420b43359816006c1f586a70e7a1fa4653401b993e0cdc63b84eb00360d84605834f066a0cdca4783a7077a306c64c8ca702d60d6c28f856906a10d6e2438489090a17646498465084a1de43c64351890e1214232833709d61e2c3c887670f5a0fac29f8c8d0c464b5a1a7c01b1816329c0c5cc8918620ecc0c5419397da14720c5c48b266240a43d487590dd61af4328818b0326192426f9421014e) (ReplayFast.packedGroup 6 0x6a60d48a2b089a129a0d4c3a71381066686a914d06a105de8d787812335054633c8d0723d5050602d8b3a82730f8cb11410f8006070c638410dad3a048205ec3af0e0902a640c825480e702ac11a400fa282077489d400385d201cc0e1810f021a0b94001800f015205f40d0812b023a401c44f837e80e7070c087810d05ca000c00780730153068c42687f5099a4152039c073000608ec0e1817d023a080a039c003001e0434087805b038601e4b86817d034204ac08e95fb023e227c25e884b2b7a325ca66400f826a000c086810f0386003c09c81a3109a4104b6a400f80060434087800f204612f43fa8138801f060c1e4800314da04d40c1886d14d1000e087810d001e01e40e1800302ee2fe40c1881900e622bc05494df0b4a4a1c53e87ef07922d5a054c0a9054e01e440c810d021e000c0078073115e06a40e1817717f2060c05e85a5250e29f43f783c9140502f6087810d001e0bbc0bb800300b6070c40c965d2cc626e43fc95ad2bfe3d32054c079021e000c0078073038605dc5fc914c80e701e40e1810f02ee2fe409c8069291e55442fe8cf500575c3c517400f80f2070c087800302ee2fe4172810d00b6090c112884d046a5b7c09c8c95204a525492194e113723d7c6ce8fdb1a5e3acc7768f271d5609fc0fb400382a2060c1778003001e145401596232b5a41dc6f3913680571454347810d00564f949028d97232d00ae33083b0801f05dc1728183021a000c823815100b62064007802b27b201cc054814127ca197c29886172a4a02f467a4141a1e2163426784c10b124dd45f58cf481535b1c9d14073821e206490382332d8e555a015c17705ca060c0868003208e054408781c31032384c3b6911d0592453444d823326ae46ac288952c801f05dc1728183021a000c823810f02a2299c0e1802b001e384c1649096801f043c086815114ce05dc17281830006411c015800f05de016c40c96c721e210fc26784c10b124dd42138beb064100ae09a82531509003e0bb81830006054440c844527ca14c430b80bd2a59000e086815105de05dc2b4807906c2060c172805b02c620640cc802b074e0ec41e483c5066208cc0a0857506e237c435a926103621f2c9ba80970a46200402784a90b6a261c9ec9005015239cc039834f000600340078d6f0d6e3bba054cf2f0152338469d8c7d19f102a67ea8ebb22ae3eca039c4db0a7a1ebc35d834f1ade339c03980a8869f18a482241b1821a06640a881410aea1ad4015818307920dc493082e51be20bbc1d885b500b644444f08f5f1e0606c20a0c183005605441e2823305de06641d88140864333d44f096071cba1c4a119c177021a070c40c9117188d05060bb836100b6070c40c837f14e2063440080970272409467a93d88057043c086815105de05dc1b0818300b6058c40c8233028222bc9b1802b027230dc67a93d914e108ce2b485150cde1fbc2da95830286422477d8daf1fee229c328414182820e741cf84bf222e45241c04141821e20644128199021a0544177818305ca016c0e185772b5e16d40a0813514de490c4f08232828305041c0895b27ce1d0a0ccc10f021a054453382ef03060b9402d88190ae6155c2aa8559069e20941e2832102a215cc33086590cce043c08682ef02ee0b940e1819886430f14333813508ea55b492189e10b6a08ce5f390892b060c843a2419990320e040a081990e864f9c119434f90320e9400f9117012e21d41a7415180f2090c03c82e5021a043c02d8819109a08d4b6f817d0a8a158c095811b025a047c1aa952f06fe159c0a882ef0cde0e0c1ca94e113ea1f044e98a3b13da290c3ee8a3c8f831a142b787c10e6654f48bf88da954b538484594de953b4f647af4987930e06c2542c9e11ebd29f61b085a510d929c62da8ec1130a39d46a08ff114ca3b12537d24920f107060e081bf120929b68d2811f021a043c40c806b2b2e22bc1a74a6b978e2e9c9b28b3a94d31fbc5ab4a678ab631a2531c45704b9124638b8f06885b195c21640c1818245320cec5c9033907560ea8490869b12f41a644d58b9e135201dc1fd007502d628a80b488b31a1422c4477808a11da2f3c4eb0bcd297e0eb8bfa87170ecc1c5466d8cce19b2021c0430d9100d601a92cc94bb2d3c5dd4a4f80e22ab222ac32508a929361818d8094971c5c6864a479cf63dda487c361121d094e08e8252869b13241a64139826604e2522cf1d05360b624ddc38d29d9264e4c98f78935b37b46e1820d1ba1269e6f68e4904ea3de2132ce0b1e5e099413649a5816a44524cacf671e8250bc72142679d2e1c5c1338d609327552473e498f9d1a4ed24c5d1e729f9254e173940288b7116c8d946a3807a43921f2c0af0d450d0e1f28342923707acb6f462d8c0618b248cc2c9039a5ca2419c919123520b67038da102d63f7a254d4e509511b5e27184df1fd118d618591851c4d176e59188331641119631a863b211a3ccc23244cb8bb60fc20fdd41503f5121e682848704d63ee2133c2671aa9122634486350b5e26b2150c65f1c6237c4150417ba11e03bc65287df2606050205ec50b2b3902d6284850f00f2206405a85ed17d6186c8df829d190e3104ab190f7025e0b1c2f988ef209a4aac34782f1017a12247c2941f1745048e41695c0817b0f2421d882d02f502d603c88ef0b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x558431094e08b1b284c21f8079122a06f45c7867b06121cb438a839d237e284c21f83030b1a01bca5a844d24ba19be001954c8b1b01e448a81bd142610fc5c7867b06121cc4362830308c6134e9b196df0485118e48a90b516f90e7657181eb073910fe15a8aa0873b401c14687f917090cd600195e685f7118c69842bf839a493207ac0f50bde45da159c7f1129907c61168c95066906360c681f084af4b7c86a909c83bb518c821417f8d26077207dc4e503d205fc374800d0d760ee48f8408d9a1e0d9478f400989be0024a684031856600c40e880791032090c04680bf00b6073488292190cb208d48ad8c950f0e0bc2046c0fb056600c40e8807904862064046805f045a021c0e690b0811b00c496782571f0a023402d898884af0acc1ba803103a201e412192571f0e0e8411a96fb1ded0236018808d02c6074490c82f0811b4b3c7c280fb0062074403c824305ce46fc89d82572b06023212bc079056600c40e8824305ce0b2c9678f8506ea495c03796352276390c5f78ded04ea35f47718f4909a63d6a07dc2b306ea00c40e880790486495c40c92cf00de0a9c7aa91bf00b6021c0419219233a19cc77b802f07423e143298c6705f60afc85781eb006207447aa86550cae46fc40c952501f6095c24042fb9422235441b89f0857f2c9c58e8b2522b223ea159c031054746fc28f4031806201e49678f850fde0afc151802705663bdc1d0925727224b3c0188f850fde0afc151802705663bdc1d0925700f20a7440c82fb1c46120a159c079259e00c47c287ef057e0a8c14e80270e96008440c806f0566495c7c383a113522634267951b05f64a3c241868905ce42e46a19689063e083417586d885671fbc121829510320bec15942bf80f20dd4aed966f0a3e41349f79622854700c403c92cf1f0a1fbc151966f209a0e8492b824305d20ace175848285470a8c96780310fde3e1426793c1033e5a2440c80870566135476b951b17e60afc106831f22b6321424142bfad0e4b3c01886a700f2546c1b096412df2360a151d2cf11ba00c4b448f8500f22064151915b063e0e742ec8dc921de14c4297951b131a08340a1928f03ca09c4373871b010e0afc6349528873b00c496790a71dee1fbc7c293c12d120d8440c808705663b5ca8d8bf3041a1a9c517964104de4a542ee8f971efe1b84b0b869f18923e32151d2cf11ba00c4b4483610fde3e1415184fb236e495c21f84b91e3608b42c68ef72da60e841ce928f222e10ac21a9211252e1a9c7f78c571f1916368db805f259e1fbc40c82c52792047400e8482854755c401892cf0fde3e1440c8ef727820a8c159c0871dae4842151cef7259e00c418f90a71032546c1068a2f0bba3d0c273928e80bb35b425a8f2c806301740188a1f00f21adc15182b324ae1c02151d6d309ee139c886811d265e0a8a159c05d09ce01e440c8031143e1adc77b88470a3e1654037866f0e260acc997858c85672e4c4198749056619f42e085df0fa61eecb059731037e1d123a4cb9d0b122e0a2c6c58d1ebd1d165bf87d717051c4e50c8a1b11aa1624508466f8cde23ca35bc031143e01e40378b8914262e2c48a858916fa495c8db80c52ae240ac571466f95ce2b942c48ae080bb00c450f807900ba19bc5be92572721185e2a686168cdf01e40378b891716162448a461781621b6a2c4c0b30a961b6a02ec03100ba162401385f9252e2a822fcc00322bd1626550823323ea4a5a02ec08300be01740108031143e01e432d851f0ff251b4446953504ba08cc5538aa911ce2a5c551916f153d00c60438031008e162492f8aa08b1320642fc80872cde139ca3d851f0bde5484b088c8f195600c432d80470032097440589c7154e2a8c54b841b0b1117e61538087006317e428f95710bb2196c02380310032185c6f68dbf231e097470587f71bc9185e28f9571259e19bc7a08e9b132a139c30b8f5f2a425124a87466f8a3e0a5430bc51f2ae2196c02392ab27be185c8c784e724b251ec11a4617808e006403c806f132a398412e941f17dd17e628f80472556456c64782c509ce59ea2c4c58d0b12399c023820d1c063674759826f236e3bb411290bf1fb516369558f8f06c217e48db8eed044a399c9fa8d9d0e6e409c9f98fda8b13022c02f85f88aaf3fa46d28e6f22363f1226ac0030fd913360dc8453150512a6a108fe488eb284c15d8b8c888b152c3418770887f1fbc7d08f84884f4a645f143f7800657920d7d15b0f99036600181ae811b3f9c11d813500f2011c046829d0a3e51b4634408da556050c7f48237026a011c1b08083251e109c04691f501b102362948003044a023488b80bf2caa088417890270c46408206ccfe706ea0ddc9478fe9046e020c09a8131044a20641b0804701b242c41169111084e0fdc9f986fd0e921cfc19c8f9f1f3621045ea44279dc63b9c74496a11c5d0fde4098d7c8763094c95243af8292181c1fb439f897a36e21aac33309aa441a1a8cd5f042633121a7c0ef000604420c0c1810f910c867368d5b1c5639a473793f3203a3e8a13fd4430f9509b62ec8b5c84cb0a3cad582ec84ab38147048d511f463762119cf0311c2504a101c26d296209920fbd6e11cf9077641c85fe838f4a94522825283630aec9ad83090c9e1f520d4c1a905de06a402d81c6835306a44a384611461) (ReplayFast.packedGroup 6 0x45c0d080c505ca267459d81bd1032461439886c5072a02cc5d3835528fa044c8c693df07ba2efc642838302ee2f2a1aac1171246206400d8167034203141ca80b3174e10fc5db8b3b037a0b944ce8ab9230a1cb438a870f06aa2bb4154891b05190e5659d81bd02ce0b944ce8ab9230a1cc4362872d0e1e035c1aa8aed05524f7c535435580de2ae41b08891112a17646429123058a2f2c122813f145603fc15a82771ebe09e40f084290b36532cb8d877683432cec49181bd0871045e5b6816700362cec3428923037a28ac4428c5900ea03145d396df03d642bc15a8ab88037059c00d869305c20bac11b82e9128e259c06289a3117e2564303854d0cee07444ce81bf2aa625fc2cf8999203e54142db89608037059c0d082e105d608dc58689290292074406280b1036e28c434996a72aa62dcc2cf901f177a2bcc08b801a8343059c33b82e1046e03148df81a107562c1a0d0d1bf034228ac36889ca834308dc0628167237e068405881b70c0e05242a686770d26554c1aa86d116da167c5db901f246e2bb21aac1670cee0eac55c41a192461b44474416783420bac0b341a182ce0d544cf8079124a226444e8bcf03422f1c2e182e1161106860e8816780f224941aa899f036e2cf455d8a2d056a0c14398879d03422f1c0b384cd1781059e0d08079124a0d544cf81b702ce2cf455d8a2d056a0c1439886c50e022f1c34380d10226463439a80c48343059c03c892506aa267c0db8b3d157628b415a83050e621b540e68395179e11a436c8173836e5194182416780f224941aa899f036e2cf455d8a2d056a0c1439886d502e62f3c0b381cd0729059e0b98bcf145a01e4492807516de0d544cf81b7167a2aec15a83050e621d8c39482f310322f1c389844d08a611745e081130c2639743998167019a0fac0d083d12ac22ea441883c083430d544cf8079124a2f1c2298bc108ba044c55d8a2d167a0ad422681b7060a1cc43b1879d179a0f340d08bb88e6701e44928355133e06dc59e8abb145a0ad418287310d8a49b48f78ba9231a0312389cb3d178e28b44078aba82e728b459e8abb056a11a40b987f1178d05ce03c8a2d167a11a4311892500de0d544cf81b715760ad4182873102e6028c36cc113220a4674348846724aa1c4a0b9c6d502e603fc36c813e88d30d544cf844d08be46745e3440988ba458a1e6cbc7083a10221cac355133e01e449284a708d2484c2268bc12b12044a1aac079124a0ba459e81bd05de2f3c33d805b178e0d54226849f0f421ccc516945915750d561aa82e916790d56177805b178e000c1aa95e317810d565e78079124a06fc93984510f2a1e5c3d0871d0f861ccc1728abb16121f6c91c86ee834306841e38079124a1d4c5d480b307060f3419f8355010e0dea1aac11f082e197c1ca881924c6020c1bd41a1a23a047c40c83330662347c30d899f2466498c22f835506a62f3c1c981a0881321f45e341a188da4d0c1f9886b0342184c20b86570c8248041e343d18d1201e449280b308120f442a293c90ce22bbc2e581171771102619f84090ff22ee2389c7e717811c0649290b517511b6e00190f48c87190c326856e8db3073408589188d6f0d7417846798fde044a323c2c527be0a52310d1dd1c89163609991f88957000c68144759b4a4bac6ad4463916e236c22f88de887f172c915434d8aea23da008c707276e15f400884ba847b196c34488190c6e2fb414384e90d123a4c1e1946d27924f7c1d28017003e009cb95421999c634dc13a92850b76334a089c23d163e0d345ab8a1310f201e448a8075037a118c5c4868708ea08ec5c58c5916fa495c19f8c83171a10fc18490af0e5a07ac3a686f32ae20dac10c8ae302264aba23aca13069a2d5c03a80c5111e02c439a841b1f32191c5c282a72bf22b8a231c23d00f2073423184ab0485118e03c8915047a2c7c1a68b57142646fc23a81bd171a4ca439886c511062df403a8681073b246c85742e3adbe031211ec34d16ae284c11e823f046e24545c580c500ea02c42a686db17120ba44c481b72aa64754440867715c62e345c782e32ae90d361a68b1f073a118c5c78b890cf208fc11b80c517122e2c8f482e924a22622231c34d05d62c7a1cec34d03a22c7a1a6c079122a21dc181839d08ea118c8d681cd1716090c9b28b7d0aca031c90c919d103a0f741a6843d073207c4830446388c60e7423a8303296a113492e908909a7000caf1446397120e745c68079122a06f423a93290e621e743408a1308c62e2c71f81b11146451c5be85952c521134885922a88c7118c571839d171a01e448a81bd08ea4ca439490a10e5a1f3c509887709a62df4abc823b0189134e18188452c52047c1a5918b24c20b246c84463873a01e448a84751426118c5c58b89171a01e448a81bd26521cc43b1879d0d02134c5be926b2c52490419f823b23a20312269c68b17122e3448a81bd26521cb43e788772a1a58a45c291210f1e11342ca882f0c81118e5c48b8d1c7e228c5be950d2c510e761818079142610fc1ce82c50b9a46fcab8956d04861354a5a822f139e497430993c8873b284c21f830300f246fc5c491450e5a1c541ce84d3142610fc571858d237e2e248a2872d0e2a0e7439490a10e621b1403c8915037a0c0c43b8b7d08c655e4a5a806f018a113433789cf0c26)) (q (ReplayFast.packedGroup 6 0x3e142458f5f1b3a399c7de8fdb041a446a0d7d1bf2432102a0c9c03720ce308a06dc0db0bd217bc28a850d035e000c40c812909ce0d34018914306f6064c873860d0cc20f4c84785710acd064e8a1837b21aa46fc001836100f220640c9848308fa16b43078c8505d62e6c1c64193a2863e1486a91bf000603fc03c881920de4aa43b795710326090c17582e129c208420c9cf850ca6206411b8193154a2e6459485db142e276c1549310869b01e440c81af0a1a17bc2f48129069a453486a91bf0a2a000c273908f1a921974ab89003071a072c175823723f2385c86f90ce871b198440c824303262ff21a6d1bf0bd217bc28a850d000620641bb813107860f243068541222e3084118838d0aa506be40c812909ce04fc041837701b6143428a85ef0bd21354018834d035e19745fb860d0c1e0efc30d8ea4869b04a409f80db0a2a00c426a850d010e0dd41bb80830b0a496403c8819069a072c8588391075608dc84283c2875720646a4434d8bd21454286881909ce090c0c9823509ce1984207858717f9064e2d6840f0c1d036e0c980da82534cbc2f984e70a420d3204cd63b0e220264094434d89ce08fc2f982c9023a5264285881906990e5601b8b18869b485c1a6430189be55f2168c1bd037223120e4c0b303910abe32688aa8393152c84991a883571d1c6dd41938ae607220bac54d23ed05c626f82dc80d706ac0b881c525320bac27482ef00f2090c0358be30a221a2c5f591050c26064c5cf89b282e306ac17584e9098212fc0ed81711b920b2414b8175045e427c33c4175845e06ac17581db098212fc0b88dc905920a5c84f830082e306ac0b8823b045e475c03586130356147c3448297213e0bac27482ef09461fbc1e489b282e306ac33a82eb09d21364177915b00f20b24ac090070a1e013c2f687f9054e08bc84f91d7094e184c0b8910f211e05d46fb8dbd1fe62c4c93e90ec83570bac0d58511152a0b9c26082d1270e06ac2888361055e188c1ca822509d2390c3ac9209074e3bfc7a480311b610e5617384c105a24e1c1194355a11e5602168c2af1bda13a4a8d899483570abc27482ef035608ec8d8951b211e59ea0d5c51f0d1206ac88585fa847b0f2408941ab889a0a8c28f81ab055e0bac27484bf00d6546c11e94be855f0bac17382af0a2201e4121822f2432076c26084bf1b922784168925706ea04fc9c391c5221611341198abd2e4a0aec54542d183b6130425f8dc90a2213a4168842d04be42b49c38cd9213e009c94b8c4d07922a82168c07913c24714119910b157a1134b9282bb1526239454893bf15110abe03582eb05ce130427d8a0d2bf60b44afa8233055e2732168d387252e2a620d5c4c10d1246c4875912f00420f02035c3610342201c27d81a106c2147c344806b00f2413401891b522b60b1474983c31d225864b40406b86c2068428f868910da4694803806b285642e430a965f0a3d06861b0808109f608ec8da929903424454274886c8343020411d90eb103211c20c9d1b1084e007c21d408190320d842b981a101020d540c9850f0a1220ec05a8829232a01a429983bd035604fa0c9c3610ae60d54040824110320684345958f032612f42748069209a0a741d591ad079a0b4480586130ce2190422683d10b0a36541ca83a087a30a748af42d187460b421e6c08103260d842b98241103206841aa958f097a13a41d58069053a413434584010c2619049f782d087830b9c12f43ab848201a414e904d0d16464c74983c90786113484f83a52a6a011c1cac58524b20f7cb2c818d04ba0c441018813297659fa0c9c3612b1e15cc1aa808110321a2c0c9851d0c6e13e41ca919307924aaca7083ab095604fa1d5c411146a12b21cac3610d16064c31b808106c219e40d587ea86ab1a2c2739231103220ec4c642d19f0a044a040c573103242cc345836101020b4431b819309d2427c1aa85d727590d561b08ab5214e044a168d2d30cf102062b982d1103242cc345836109d2064c32f95f325560684aa885a5002e493c84f83c5010246e43e442d18ae6090440c90b30d160d841e483c30c7e11b41688355053a04d435a83952b8a2ad48254395847e5404aed435586c20f242b98819216618fc436945509f22e841af81a12b1e0a1c26c8479074e1a2c2b48623047e08ec173853f0f621bac31b905105920bf4a1394af211e4afa168c3612b1e0e9400f904d268e21b20d0c4c9099e130479d92d0822f045c1778170822f006c59d8923022e2c1c5e58ef90e561f0c394871d0e621b140b881bd02ce2ae40e1800303422bb44029247028a2efc0c2844d08de52cc08941a1a246047416282450db649dc037877482e3059c40c892300362cec08b8b07133a461c39687150e521c7439787bb157205c4051811303422bb460c899d02ce006c08b8b071676461c394871d0e5e1eec0a4864305a506860a48685100a491c5e58bbf08da0e548b28ba682e32ae459d91870e521c7439886d50e5a1c540a48923037a2064b018171174e11340d08bcb05a20e5457642d1a30e1ca438e8ab90e621b540a481bd02da04043628891112a448c12282d305a218241aa43958d120aa41ed94890c062edc32085cb10620d720d0c14924f2201412281a086ab1a1494e91c301a602b40578221202e488a0d0d12315d9045e0b3801b1246) (ReplayFast.packedGroup 6 0x46c48758e091aa237947b8941f1c16005401081e901221b843728c6d0f56380412a8743067a0ff4233838b1bfd09467ff825119c638ac09f92991cb6015c18b81d703de356c71b809101c61a943658e6b01b6507c804425184a20b3c0f783c0859f4f3c06d82ce8783094494c8fff059a036c1e082691e550f0606d8ef11b424a641e986e90dca1aec3d5826d01c60f021e9c1e91fc90f0604880db1a66074c96c8fae859b074c7ff8fe91a6e3bd47d98da51e5e507c048831700ae32dc0f442519ffe09d4128813f26821ba437286cd0d761eac13680e325a909b6796805d1da635b474092fd0ad21042128c1ef027d088e2b9857505b107be186828f275243ac00cd5032b5e0a52008c0371ffe537c06d8e7318b60bec128801907a6088c6788cfd19c634dc99a8cc31e7214a404886d720a207b40f786e10022409c2058d0884470beca708e7329be036c7ff82cd0dae083c8288e851d76359437086e90dce14a404890270d9a1ecc11182cb04da3a3c071900884db1ff433290ad04be2fac1f5826d033d0b3617d94e11ce6537c06d8fff1c5639bc6ad8e1d0a52024426d82cd2be60f4472d85730aea0c5c279870b088238da166d4e11ce6537c06d8e6f09b60bec18680230bb20f0416643d385f6094400c94e129be036ca0f87fd0cca2fac1e842fb87a6334a128c2fb006e538462d8e7329be036c7ff80230802507c884825104ea136c6718e2b1c3a14a40488055078242b41f5831b01ca4d9c0f783aa8817459c1114401a9c2537c2ec8e73061a13a406d8fff0046102c2008e2b1cde356c26d9511059a0b2cab1967d0823032c9c842cd806a39948568e37059a4adc3d344018dae083c8288e851d7635943708529012216cc3e3902721a23a3c2bc8400881733f46718d37198614a404881e90b661f1c37090d11a1215e4813840181be4e7411142fb806e5384a6f80db004657cc1e8856905f653921f5ce65041e3ac217dce7329be13a47ff82fb07a61004107943107d510067158e6f1cb6547c70e84db062e13cc5608e652a22297c0838ffa87d7533c36b820f1d0a3aec7548d651c9e345217dd1b921ba3ffc6698cfd19c634dc66185290fb23c9413a8d2d01be0c0444982ff05f50f4e6df820f1b990f4603c9390879b145414a43c1aac60a521dfd4e91ec90b3e7378d3704263d9a166cdbf1cae38da128d64d1cdd082e1d88eca83f30a3c95240e9a54a01e42c08242806f00dc772407b86061c6201bcf95006e348c105807b1ca2360c96290270dc207a409a8f4104e207e201bcd831ca200dc105807b09be4b1481386e101d207940f48f931d46084c06d84fb1e823e0c077828f0cca081418682ec841737cc7c9807b1ca2036c7cb93410dc2409c9628d8280f7360c03d81f99f2e036c7c9417585964ad203dc2cb1ca2137c1e08df302ea3c44077820b0ffa097c921858f051e3a8c09a8d232ba601540fc82251f262fac9c8865b01960d8403d420b82ea3c441e08df31ca20b2c7a08271217e0894077825f248613042c5858f20f23e4c5f585ab191d05d61e08df30122394401e82cb0a52137c0e9826b059e15f482890bf0dc21b9437582250e0e1eac7d18f91059a3d040ba95bb1f1a1b7c6368c6504a213bc027820b1d450b360c18e5109be414437387b318e60c341788f8f0c460c042d1854d0cfa132a0bace5104d60f046f9803d09be414437287ab1f463e440c183bf0dd21aec166817502de06d40db8c0d074e3e1421a848108fa18f481a4175807a137c13590510dca1eac85f857d0a521b4c3dd81750c460f3429e83a70e063e121e6c54d203505d626f90510dce1ecc18081750b450efe728803d09be414437287ab1f463e4437486bb217e024429486b9258e194c1d384350902188c17583bf06010f0672883c1059642b478880e31e490f0672887d91f190efe2b488088757024491193f287231bec9f9438d874e2f9c68c8f4b1aee1eb47b0914905fe37b41a48f5c86bb1344725435184de098c6f5434d86a235e217bc5fd2e1e08cc55e42b191e2028c1588968855317b484f83c4851753d4b6642618b26103a108c28b1aad066e6c289fa824b06a474f40db81b604a4273812509f214740cd813f291e01a427380db19ca04920cdc4f9143e02d4629412581b604a42738125027e066c4d28c8e833704a4092813f2556066c7518eb31d523a6c70e8dcd06c609bc9044125824a084406d948f0252139c87b8a5b0bd20d72108c0db291e066c09484e7008e022c02f831f19563a8c7598ea91d363874801836329e606be1318e8e824b036ca47819b00f2139c0928047026243dc007808b17f226342f785e90ff2017c6128261240a3a8c7598ea91d1e38743c88eb0824b036ca4788190252139c87b8a5b0bde17a40d784fb191e38e411d9389024906be06d948f0252139c52d87f90bde43dc8a68069195606bc43694e107be08420cdc0db0252066c09f948f14b6036c094819b229a139c43f8129033604fc0f595710ff217bc06d948f00d206bc43694e10423282451689d9141611ac502854b05ee1714341860307e1066e06d80790252139c95590f7209a066c10880b5131a10ec01842118252036c27390f7033601e482692ab1032563c28f8847235a08420cdc0792a6a066c1ef421189ce147427b8beb0ad2563c094843b0742))) (q (q (ReplayFast.packedGroup 6 0x95411c827f86ee019c09f425584720954033c32500cd09562fe84eb21c6161409f804906b60cf412a846d1bce112a12ac2392c7217f4ad784d5237e4de211cc2390bfa523c275833b027d08e627495bd047109464e893bf139108e609f92ab0a35089e1928018841712cc7af4207841a33e20fccd5b1cda0eec73441e983ca12a48ec41e3864a050c26e80db1fc9076e01f939683ab4a647654193836605f4b5682a48303213c1b4875482e30ce43e88cbe821b52e42b54107aa82173406d9282805b14e44c54019806e004400c8067009655440164067806e004400c8067005b00b47ec406786c200b41bb83711cce34bc7d5805702e23f6a016c067005a1764083810d240212acb80410da23a012c00185d90956044493080ed2be65c3c6dc87ca820f012c0018757005a176408880ed020e57cc893810d03025c3c3e583d529d906062da863b0c3904368938003211e5a8c1eb87cb0cd9041e033804b00061d5c083802d0bb20434865919d27b104362ec810d221a46b49d7410d86fe04d4b87410789d213ac17b813506fd019e001802d0bb2012ca4780672e1e04cc811839f23f100b60168a2e80cf13a488a406389d21472016c02d06c2523c03185fd28da59a4403823b0d1e3a72031d1bf005a0d8409684ab2c1e26e2016c04b005a018c2558003025a04cc088908f23f228bc033960f237e0b144dc958106fd019e282963f2156081a031c02d145e012c03184eb291e450c25580db06fe438c3d281db0006453486a9623272a449c0c0885f17f9018e02585fd28da59a4083804f00ce018c0be8757046657d487582251e72405c03e86af0d62409c37181e31cda503c7154107a172560432b80030eae4712016c05f026a4aac51785fd0f9a000c09884eb0f4a195c8fc884b18fd00660088037003200b475b402b8bfa00aa074c04b187500b600c8fe5005a3f9c73584e3009603fc7788da10a5200f4a1086e10dd21b9481386bb0f564b149f98fa3044e3f7c0c187571e5615f40ea860120b230346ef92c7203606dc9329118805b006473584ab291e0d842758f23003203a4083810d27d600b47d7410d9a663cac1318192820f03a4a4783610032041c09a8d3314ca3f92083c0191ec503a600c8eb6805b3f440168f2a8133012c1a7401981b60064001804b0eae08cc4e5406d8b7608ca01ac65517f9008e0018dd6803300642f6881900d9006603c84ab09d22064036809901d6000c0834011806e004401a801909d212ac074802300da17b404c800300f203ac083c06d061a012c4d495510c3220fc17840eb825219842b98593081e4e4204cc5ed0bea03bc03c822305b24e4411887cb058a510a036c12909d24aac02595f3275a01e403680ef0ffa088ca378c69272101b6186812d000604cc025952526ea197c333809900da442c19e810c80db2ff417881a300d903a600c80350a8613ec0258db902fa04cc5fa4019803204d401a4019806a537c18680e901d6006416440eb806a537c074929900ba12acab78079058a4e447ec837f156903a601a94df045a000c2c6405d83de0a3c116827e806b00d49e78ecb000601741168ca50415017601a93cf000604c4075915e806b12ac95594e109f636e416780db009603a4112823b128600d4721961f00ba05f43ab88e0806b00d467182711e7100d601a821303060c82074d2ab29c213ec6dc83bf059e13a406d91b121d64a64033817d01d208ccafa94a314ba148c2b48107006a338c6978cc31a121774aa54107a55613a47218d191ebe0e341ca40e9a362008487580790536301c1118242806b012c1098e671cca396ca8f85dd06521d5c71b4011802200dc01a92ab1cd64aac0838e0704ea09a47f380e91e55041e95582251b424aac7f290bf1de103a627587a4806b00d409f405d877e3ce410993e2806b004401b82a700ba39ac06d80351cca0c3411d82391286495ca918107283d00d67358dbf1ffe07a467180db1cde00d407481f8806b39b426d85d9006907e671b80db1cde4eb413e86c881d3036c0748e6e83d339ac06d8e6f1b7e507c074c0e9047638744a194e51cb6547c56040e9861a099202ec011006e017470394df045e08947788fe503d23f94a6f8fe709d603a41348f2b051e1484ad5908083d309d4074d0bf1b4101760088225006e036c02e82fb1ce62084074820f1a6e09d479c40e99d7609d485f8d6480bb13ec11784e9044a00a411d910d191e250c2fa89a90c32017406d84e9221a17647ff80e91a121fdc69b40e9a83e03a436b8fff20a21ba436686e1204e07a47968ed3201214a4006822083d3507c0748fff0fee0b32074cdd91c1242fc6a8405d851e108c999404180ba3cb47408ed2802300dc00892ab1cd64aac7f28ef1255603a47658079272246b42b48da11c0e010418684df02ea3f9c0f4863f06b640cc1d396b902c619420f4cda11fbe20b41dd865082eb14a40488079272215a4020830d04ea4d0418086e10dd2188c81386cd0a2e05d400240e9a5563c6c95291b501d209f425e8569048204748d687f32b5e3af40f481f90a4204f4b8792970dae070c82886e70dca1c6c3d58f631fca3bc47f38da1057a34547d191df263107a675e84bd00924aac89c941f1fca3bc4a888d14802300dc7ff8011253209446698dbf1bb237e410980571bda381c0f780db09d2) (ReplayFast.packedGroup 6 0xa40068d5b09ca0c9446e8243060604d46bb90011b3a177438c43019ab60c0400642f781ea356c006910905ee0c061b0920885ef003407a91090052356c03c82430b024a946d080311cc20e9c80084c281eb0bdc07a80291ab60c046d08129236e4002180cd5b093a003217bc0f5074e00c46d041a5a72235da07ac0f5001a330c6ce83690052356c272880d2532359207ac00d198636741b481a51ab613944fe8d8e80bb01e414e402985b200346ad8d9d0052363c1b1805d1aa2315c6d2405d9b3a00340148d8f06c608946ad82f701ea0c046d29515260235dc02e8474860303d46ce800d0052363c1b18d5b09ca0c044fe8cc2860308940148d8f05ee0034192830081eb08940148d8f05ee003419280f5034a330c180c04700be022c06d8378834b356c1098da1025235da07acd9d001a00a46c783631ab60c946d28301198603d41bd8da1285a0692180c00d1ab636740148d8f06c6369409a8d7704e2482217bcd9d1ab6359417b820f200204d466142f7801a0d8c6ad934b0de21cfc933402985ee00a407acd77001a36746ad8cc304263152014cda105ee35dc11280291ab6003427c940100620dd41ee8565074e0e3c07a96851b490bde17b83011b420dd428f430185ee36740068cc306d2356c272880d1aca14148548da12da611d490442f785ee04a46d042f78bb236740068d5b09ca0c9446e8da505ee330c16281351aa2442496685b31b3641ac6b642f7801a17646ad8369195e18bc6b290a91ad90b7e1b28f34834b0034317820f1ada01746b2400d9ab6367400c8d5105b236940088d83001a17646d092ab2be6330c27e81a4801b368c00c8d5105b236940088d5b22621ba436691091b3a4b540718d6d000a058c00686e70f661df4370902915d2366c6c184b10c4618a46cf82ff1b260ffca5684050856109438284952d790b6606d8da0859f0c9400842cd9b3e0f246d187ef0c522aaa15ecabd283602ecaaf863515210aa6051920a854b28d4a6d429b836e06f44b44261a2d242d212ad4171a6509469e980191c0d08e60778a44822f01e408b41f384ba5afc8274067805e04cc033418b917623e44898177121900be113802e81ef13d46cb402f83160b1c07b801f005e0a540f982390cc2365c2af9353258243743378bfc8473062c14a802f00f208e411a91b9018634a211cc1f300f2007caaa80f72246062c01783250c8e004483d819b20e907ce0c58295005e03dc89192ab066e13d4079d1b9046900be01780a903e6012440c801f188a062c95582c701ee555419295b509d65994ab0925d01f100be05481f30092007c0c583730ff204bc95580f722460cc41e282950c8e30f401784c7099e14bc1c996af1b720fec8dd402f80f22064017812f2a4e0e9490880fd07f203cc116850683e702a492691b9031603dc89181f302520dfc80396a5052907ce0f9850d0316206400f84e90bea462433790dd058e03dc70c41f3803e19bc86e818b058e03dcb32956117f9062e0c5823900ce04fc024801f06ee17f41e29018831708e4033813f009202a400f837721c601e440c813d023e04642fe931322e64964858858509aa03dc891955505be0dccb1c83df0bfa13ac024881903164a94b57823709120bc20c5d639103246ec121817f072e062a033c067047103de11380f682bf56ac320415980f22fe2088ce051fc639a47e784e303e503de03c921b01ee13ac2c38111294229ec965948b004e03ccb419080822303dc2c3878d027903de3ff921b003e0a9c16380f7034646e495596652ac2061416382a7003e5554192811081ef007caaa8325103203dc8f284c909820b948ca811180223e0200fc25502220264162801f058e11348df815905ca4b2c1538325002202dc0af41598222007c12a82c502b2217c9d54159a37e095408882c502b1044612a8819022209841284287938e239c54b807511ce1dac54342618bd617c427585c718265834aff828684a30c9400c8325089a095415382c7237e507c104c01102bf5b444e84111803e365c088801f04aa0b1c2758209077a46fc128902301b209846f3847f02be0bc2130c85f1069094610483330c7e46fc00f83252c3a517c00889b91fb1082608886592baa036431f91050905044640c86590222199c45286610aaa13ac2b891ad0ab6156400f82092bb2531c80c420984aa0ccc1048079000604cc8e34209864a004412a801f058e1134b92819bad6e381a088c01f022213ac9a241118ab2007c209945f04aa0b1c8df82c50ab60a9c19280110ebd007e274801f21ee095495584e9003e56f48dc85f5058a0b1c03c88191352044478e8c3f004222d4ac08af082230954274801f2b7a17d48828129058e113419280f98022507cb92401f84aa17d427485ed25560b1440c85150a1a044407c89a90c1e186c0cd801f041229fc14a419ba20a206423d83332e3e11fa07cc2552556044486e83710a2a17d48828129089a0c9403c819b002e0ccc13092571f0e094412a82c520d603e41728d9484c30f3412a419b89d20cf40cd42518022507c51682511195066e12a92ab022220642a285150bea441416382a7089a0c94af581b5002228b49b6819a822314341b882550bea441427481290bda01e440c804b000604cc8a484ab0eae0444847833d17ea0f647898e3d08fe0aa426b826084ab)) (q (ReplayFast.packedGroup 6 0x3ff402b80db001a00042268569004e00dc00883bd0aae0384af885270a523ba2070c4db1ffa00342b48c2d19c6398c18c85271962416c6138093019e03343d48165204e40a43b393310e0a38ac0eb82211b16182c02983e9032a1e243b28723086203768e8907106864af2029c05301c21a72013c56901b900167fe80010ad20014013801101bb00a40654027847e11344f891df235a2862002c05701b639b47f4802904ea00444e3400180ae009c69a800d01b639b47f486d7005209d49a080110dd21b3400280a30001009e1d38057001a0ee401b802719c65ac473382ff1cca0d244328e5a804f00341dc80111ffa15a426f81e50dce1ecc013853b096e14a406e805701b63bd206ec2750b51009e02b800d077200dc1d980db004e3bd477482ff0fb23baa013c23f0c46137c00683b900223ff40f286e1204e4b1416582f100ae15d42b9823f074e004406d80ff089a43f407c9725182e4a5c13a802705fa1d2c7b740578ad23f9473584df1de214a40068097005200f46998037002200640f296710352381c3708c9b0c023f7c18b805705fe037491340b5891e38da034c2551fb1010607f800d05ba01fc0518a4f04de4a5c3d690cb1ec100260208069001200a4008800d012e086c7928d0901be0692004c04100520044006803d001101a606d802900220034a1086e90d6600dc01e80971a6e02d428a89c4808300a4008800d28421ba4359809704ea09a403480db1a6e21a402080551d7502d6af990651f650206275852080d300a401b819b1fce208c27595af0a41010637287ab0dd21aec006803d047607bc1364029801a00f404b823b0ad20c94014806929be3f9494c83b9196a0102034c0290ad2003403483b901ea57c2034cfe50053020403480290ad2003405a8c571c1102d601e83b91792315c2948dd8810301a40148325012e08ec0068081016a0ee4a178e7f25320bea05acfb1253239ca040c325012e003412d945480d3036c04b8081001900a604b800d005201a406d80819a6e02041b48fdc80d30c940344029864a00a4034c097001a5bac01e85691fca0ee4020c0f5179100a619280410a2a00a2020c325012e0034020806907725152034d2af0b2a01a4020836125a2048c1b49113016a16ea091c097250a086405ac0ef0526088a020c06909ca003401e8097047615a405a832b25f653cc39d826b0f56048c875828f0081048e7399059104102d603484e5064a025c83f9091016a203475c40b58fde0e9c11d8427038a12e45f54069864a01a404bc241012e036c05a92ab006e048c1b092d102ea075409a80470262287c5fc8e53255e336447041d582ea025c95588dd006e07542b492af019639b20eac0970482048c1b0829d01b64a5ca0f81a58cca1ff45f541758482025c0918361016a563c82692ab11ba00dc06d800d074e3e741dc90910fde4a3c1d093ef07461564a9a8fd30856011c35382751fdd048e04b92ab01b6048c0ba81d5034a4a3c13a81350d4d075604b81232556482401b41a5812e4aac01b80db02862374195873b0f5615a40d28fe920b23bd20d2c097255600dc06d814311ba0cac39d87ab02ea048c13a81350ad2382482c8dd882eb025c95588dd006e15a40d281751eca546c68d8bc882eb048c04b92ab006e08ec8db80b502ea17741388a2f29e6083475c41a58246025c95580371ebe05d413890a729e505d60918097255600dc11d91b701b64a3cb508eba8247025c955803701b6050c2b4800d1cda5a2419c873b0f56416471540979fca025c07ac5291de1025e7788e6b1fca025c09a8e071d7a08ec2b4800d01ea57c4608801081eb3f941d38f19009205d480c8fe6812f3d8c11d809701ea0d8499f8037269a0904b838011235a4cfc0378241047e28bc83c86ad15ea19fc0df842109421e6c36180d7016226d44db40f59ec608ec04b8325196a075404b8361064a32d494d85770d2e1a5433995af067e4cfc037824119e6598c83c86ad0e9e2bd2065cbe91c55025e00680970fca025c0088037074e4cfc9a68a2f06b65c3a04bc569001a025c01e8e6a812f025c0088ef11cd65bb47f24097a93a0cac39d87ab1de241647f240818ad23fa469b964f1de901ee9f98e2a80ef23448ef88da805308ec34780b501b6090440c802900d20a9c2f68573061a3104ab180771f0a0f0c61f8123050e008ca0f4077816a01a4186850f103214242f68beb0c36558c62085730d1e036c298882924fe30541539501237e008ca0f910e80530b1405a8068801b003416c8da4801b00a46ad8595001a09c488484751aee03bc3fe82231b41003603b8cc3001a01ec374873f27e2367203dc00d03ea356a03bc029001a356c03b8d77026a35446d0807b1ada30a404b808118ad025e03b8d7700f635b4014800d1ab60c942ca81352212368405a8d51061a0b346e08c570fb250bc90883611b360e9c84880972b1e4fba03dc029001a01dc6bb81351b4202d46a8830d008609f416440779b4236742ee8d5b04e200a405a8abc805303d46d28029001a356c272832511ba0bdc6618301034a0b7c10981e71b1e1ba494c86b31aca0154611807706c23684065851f0486176403d41a5805201e40d2430180f2356c07a8da504e200a40d242f781ea36946ad82f7060209c409a8d76860301e417b80470602022c02f80f51b4a) (q (ReplayFast.packedGroup 6 0x1b143b187bb144209b48ef81a9089a01bc93691790d4200cc05e866f129d02f60498451068e02f2072ca2d01ca0bec4a68945127e214c8c140e581ca28040fc8a2504c2461a072c0e505ee27cc4fd80b308be22a2072d187239a1cc451196bb043502d606d804381ca02d4021941f0002059c0978137054e00c4955806f061a2a5492b83c30792001461e90ef089a01e498483df224a5c5c53540b581ca00041ba94010c8e147a021d2ab006e03940a1800100620e9c0fe832f0e6e1a7c9578e6f1b7e394c72d80b5008610148348e1c816b4aac01b80e50286000401883a703fa0cbc39b869f1cde36fc7338e531cb6010c70e8c491cca0ffc05a8e6e80874aac01b8c2922b638dc13e804281cb4aac01b9297000200c41d392af255600dc21881fd252e000401883a71cde36fc7338a49085a177406f80e5219a0c8c7328579261910c60008031074e4aacb3d442d8bba07f42168595000200c41d38325255e0d840008031000a3fea216c4e10002169c3e2873f065e0e9c01887c71cd5109e15c91f70c9e57da212c22f1529075e0de81d683571d4423b81aa884700041748a9488230ba4144407990325c4202bc07900ad062e03c818a80ef01e403b42d180f20b42158c079056103ae03c80ea82ff20640bf401b80f2006a205c07908c5070603c81c08803206440f43fd80f21de21fdc8190cd10fe640c878687d701e490f43e990323ea21efc07918690f6640c8c4487af01e44854121903204821eac07929250f4e03c966a879b2064aa743c580f2473a1e0c81926e90efe40c9062873f01e4a914397903219aa1cac8192df90e4e03c895e871b20649cf438b903242ca1bbc07920990dce40c861886cb206479d435d903232121adc0791b51007640c801c82bb20640ae435980f254da1a8c819107d0d2640c883a8687206441c433d80f254ca19dc8190ab90ca603c93cc863720643fd43199032183a18bc07911d10c0603c88e485ff01e447642fd80f2233217dc079116d0bde03c88d085bf01e446742d980f2235a16bc079123d0b3603c8930853b01e4484429b80f223e2145c07911a50a1e03c891c84db01e446c425f80f224a212dc07911e9095603c8926848701e447e424180f2401211dc0791241088e03c892e844301e4481421b80f2236a10cc079122d081e03c88e283f301e446f41f580f224da0f7c0791171079e03c88c683af01e446141d580f224d20e2c0791201069603c8904832301e4460417580f222f20b4c0791265059603c892a829b01e4483412380f223aa088c0791259042603c88fe82074dfc134808c81f3036c2ff40f5991e01ae06d806a81c313740b840dd99ea036c06e8d21040e33b206ecea1051500f601e8358819b4cb41a8835c819742042e38437090102e65bd8b170fce2dd2053c0f10bf102962c88bfe812f3dec1358f0c812b0ad415b8a2e811b023478a407b88de134a031c0ab03224c8a02bd58d060a06f44884041837e0a6c02d8b16807b036c2d840398396172c2b04029870605da013c0791191006604883b909ba05a42764015941627bcaad91de80131454b79400580f20014023813117f20b5c826804723ea017c098812b026a0a7453791ce800b01e414e8037074e0004002858703fa002409494a118c253bc14982c1201a0cbc12182cb0e6e08948138fe52b523bc2004c037000a07f42c38079053a0e9c06d94ef065e1cdc813800904be00341658f65258a3b6a004c079000a0e9c01b829d001200349bd8e6d273638aa004d2af04de036c703400580f20a7401b83a70002001428f865b0bb200243fc90f12ce64a5c9578e531cca39bca6a8dbe8013000428f8079006e576c0308d3d0286003422a962320721cdc1219027044a002494b82c520d50026957807b1cd900161d380371c0e3f9ca178e6a8003015c2b48001001a025c06d80091cda07e47348ce31cde405cadc87af0d761cfc081800502d64b1c715400980ae036c0068029007a1b5c00893810dd21aec00481a9000a05ac9638ef504ea0422004c00d0052004402b80db0dae4e0437287ab0032025c00085691fc234c47028eef20b200541b085150012010200ac0011fc200342b480290022015c06d86d727021b943d580191dde41641d38e05012e34c401b823b017200548d88eb500aa009c004928b1ec1009e02b80290022006406d8001278e15a436b800d27021b943d58fe1202a3efc01b80270bb2044402b8097000215cc32585d2804f015c06d80011fc63f84006802900221b5c9c086e1006e00f40e985692be6018c5178fad09de0c5c77785290b2e14ea002c057006e4aac00c8fff002200042b48e051b7e38245668e0a800300140e980970002113402b82410ad2003406d8029007a1b5c01b8011003207947048cd31c161b8437486e5204e1aec3d590151bfe0bfc7008e03063615ec3d18dd9047e14a404893f3258a12ec29d8627004e00e44fa405393f605344fc40398aa254f4851872909e20fba013c8d10f260292002c097000236fc00c83252d12338c01c8e6d0ad2032a000c0970002113402b800d01b63ff40028027194634d47368fe903a600a436b9341006e004437086e9077a409c81487670d763f0c05383190fc6024c06780cd02ca014c1f481951de61e243b287230f3e436c96e80950a5a0374a2e4027800a) (ReplayFast.packedGroup 6 0x41e4158416d84ae13e428085fe82bf166482e4101820205b20a5c225049d04e6ab083512cf1049e22e80a307fe3e22071d35f288e193c2f24063a37e049c16282ef057a018c4ba893f12ba01d40718977205616244a893df12d9038e17780f90d120684861808912da0d044b84063857a018c59d80f90c26558422682ef03ae27d403a80e31b6a126c20d816726d6068404440e38f361b0ca3e812280c70af417781d7024e0b1415380f903da018c4eb89c313f2114c07189f70112588c0d083e3145a4dbc326924a81c7114c20d849b0f321c54173948913c9018e0f682bd05de075c09382c501f201d40718ad10272113431b814b241e02246cb85bd16860d0420d8b2d09361e643cd87730d86018c06b414b834226a4b678b4682732a3c15380f90d12442c32092350bee180c30a838b15f22d1c1ed86170b121c845288b2d0de60b4a071c07503da1a2415e836105de075c09382c5054e03e422982a92216190491a815f0bee180c30a838b1e52052c54980e3249604e4546414b83b2052c2299155013e091c564883d15aa09348b08e351b6a22a42bf80af0755091e0ec809f08a6091c1248afd22c24efc34188a907ca22aa154c12703da114c31b82a9034226a42a2936102cd0aa60f6814b05de075c03a845322aa007c07c8623218a0aa48b093bf26c21a0c60282ae85530aa40b341ed857a0bbc09382c5054e2d144fd8ad300ea2a440eb82e715f6491c39087230de61b1410b90b503d607b459796df14a50b4e48d8216857b049c07c82bd03424d1215ec2ef03ae0a9c18287290e3a1cc43ce82c501f21a240b381170fe2113432086030c2a184c16a8959099a2ada093c0f90d1259a4320801f0bf617342fe81a11d220d8417782bd006204fc8478d3d1026049a15ec0f90d1259a4320844d0bf617342fe84731d260bbc0eb81a102ce045c86090ed0f2a2ce45458acf0e3a0b9c9238af6855303e49a2412381f21a24749811281c7075c30186130246114c0a594c5220220ac1808827150201d424d875d0afe1e543cb879b0146027404f871d0efe42643619229086605bc06b90b501c614b41c480af2441048e0918897151d08fe09b802e81f303e4344823f00362fdc40980f9047e42044c68f62847f08fc22695550b5e16b400d840f0826059c06282ef03ae10e42d685af0826059c08b823f089a006c20780c506760bbc121950b165638948bc93c307060cfc3fc8442847f006c2d685af0826059c2a291bf022e4d841ef40f98c6603e411f9555157108fe00d80f915160bbc4ac8613156e0c5c22990ec81f3006c177823f03ae03e438e87290e461e7430982a902ce045c8c282432a16451a11fc6332aa903e607c801b847e006a07cc6130c2a180c17782d3057a03e2169caf716720b4c8388c19159d0af618182ef0c6655540eb86130c2a180c15382c5057a059c08b868329821cc4394879d0e3a0bfc4ac9621156d0bfe18181d70d06127c16ac68305aa0b4c575845312c10b564b3962116090b4e1ed924713350af6094952c85530d24a9640f98cbe1a2407c42a1836e0aa2144c6211be1063632a818c808306f40204039858e00e2127c0011529088e11f8e60824f049c99b420981de30720fec1351085063633082a082d30f3c968411b831a124a088c0fb054e000c1fb95e70cde0474237811105ca21c2088c66f0152000c144801f070102a600180b500060a24026c04d0386000c1628515005e0a5405483370222579cb6f85668223000c05a404d81f60004153805b0386000c28f802f016a0fdc026811b13fe0f6207dc2a70386000c1b0800101f604a428f82c5005e0a540b48337016a52bcb6f839e81f70d840008a9500b607f415381c30006058c1778111058a00bc0c2822320f608d46d3844d1cd600341048e0701f63f92111c36118f632d20fec361000607f4192801104d907f61b096eb00ba0b9405b937b033506162b28563121d05a617282c50386000c8f2825900ba46e20a7c00305110446164826d00020a9c02d811102821164183872d0e621cbc3e786c50f7606140a782ff0446109c0b4414f8282047402d81c3000601d4441927b037a42bc05581eb192a2f940a78a952dbe550c557937b016d061622c83070e5e1eec5ec82cd110a596c03a81bd14ea0e745d84111859209b400082a710a607f40e0811117be2d540fa88851b0a01d493d8a790a8a42bc0a9c0ab03d608d2088c1c1038604445a881a52aa601d462c8a5716665b7c06381eb192a085c0aa86f710222d22088c1c1157a070c00191450fe21cc4394844d08a21b1438e8289030a134c037814502a62f5c08888ad0e6a48bc5878d8522da222416982d50a9214dc12786fe83fb000415391f303fa2d4c2d0814c83fb10848f9885300b607f493581bf0f32178c15e41fd80b60c040fe909a84db10641778001038600bc02d800302c60f14006803707920f0c7f28e0708de0e0c8648a3104da28ac6928a28878b0bbc00081c3005e0b94162805b054e000c4e58c912dd60f140cd44378a723f6a20cc2ef0b6a26147f343fd800604fa1a2c41924a5075e1ad834503ae0ff221ac313086308bc52241818e2e0604248420184022a52216c86f2acd0ffe0c791628013002426a432f8d2603e2191c5832d210986174893883fb113426983d4817b28b418587310e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b44091417785421b1cb054123824605dc0e88a8a82ef048c1e5816705fe06c418b830302460edc93787310daa0fdc4ac91db022644148ce8659089a119c55b81770e120e0c07f839f102e0f0a1fbc12324322afa1dbc5d9076d06c64e581b1081256420d8c123237e0c5c0de83030246486455e845926521cb439886f30d8a06c403a8883042e07ac12796df07ee4d6c93d80738a8a01ca0d8c1232432116455e8317037a059cac581b0881346fc09142ff80b6048e18b8123049e2b1409180c505d2059c2a68ab90d060bfc3df856e85ff2ae43ce925112b1048e11b8a8b08120bfc226812312b20bbc21c41239572473422e8453157e048c55b440995160bfc55c840905de272c4ac959108ba114c1cf8113231a2ada204c2ff089a102421cc4d32a0d102655e816715160bfc55c81bf0d061024ac88e3f036245b49c191f30c522b0c5b990831565102655c847713a90edeac889ca85ff2ae411b82fe875f438c06d966885ff43b454542f580e20bfa142c1cb005e437a141c0a308110a061c183c2832b03e474941498c0e052417a8281050a0a0c0ca94708503181c17a83b7075e1c941409278880b037c201c0ed1ec50fb606f8d18875f06dc1d743cba37e2af21ccd6df07a102360468644870f152c05992370b8a05141c384490ec6100a180c54d22e909ceb168112847b370c1398e7c81bf08f41b0806f0552390c06f8ded064a0e6406d951b06010e666bd8ded00de0aa493387410dd61cdc8138e0f268248247708a471fd20334048805305960b840a5821c80a70324965829900a61604178423d86c201bc1548e4324ce1d0437580df1bda4d0490483991ef25a5476f852904790e6606f80b486eb01bc15483252a3508f606485871c860d8403782a924ce1cdc81380df0f161e341278053043d037e06f836100de0aa40988e4b014e3dac93387370ece383c00180471ebe32945fa8f0d27664af47a8840506ea328452340df9c860d8403782a90262499c39e877b0006011c1a78bf501be08f48658f5f06c2176407c801b08521254b5c423d80de0aa419296330479037e2fc80df008e0d3c053836100de0aa493387370ece3d7c904826721f20e647b68f2f0f224af47a9840506ea32844c9439986c201bc15492670e6e1d9c7af826b1e0a0fb478083751e150e3e9f986f906710d9615496d9227a37b21a1c255033a2cfa18ec6cf1be90bde00195e085630f74127425f81520ff2036c06d252d06760de9181060905e6117822d21f6172416d40bd84be059c5a09365175902be051947d02f202b405790170639014e0e18003027900a62368009005246fc0eb80bd0d060ac407c81390c6e18f40ac946d089a0674289836500ee43b49df936113e619342a689b70c220b9c1c1839900a62792158c009237e49a40148a01001246fc8ef80bc82a308d412740bd88da075c10d89fb129a290407c81390c7a05642fd844d0a260d0c8c2843929961cc44de854b1b321844511838f143100a600491bf08da19dc3118151127e0ac401483cb127e25340eb80bd01c905462368479239a0bdc24489f309160544089448b88da19dc127918d07ba27e41c196aa8913117c9df4479801246fc23689fb05624dcc014c6230052253493491de80534734511824f231a0f740148a38856346fc00484790562286223cc009237e075c016c46d035200b223bc9c3239a24e2239d257049d01962598fd880030004032423f800208fa212c0010849039600080e48403000410040bd800202f207ac00101e903de00080f680cf0004033402f800200ba168c00105a10a8e00082a288e3000432341678002059a08bc001022d00c6000803087a300041e8446d800228b222cc00108b111ae000873887d700041f5446980023f0206cc00101b1118e0008806861f0004187439f80020e7a22ac001191d112e0008a4c88870004b5a44418002196a21dc0012cdd067e000819e8867000477b435980020d62210c00110a51066000943888270004886440f80021462200c0010d350ffe0008a5487ef000455843e580022cc21efc00117650f6e0008bae8443000411043d9800225da1e7c00116990f160008b46877f000453b41d5800207521d9c00117b10eae0008862873b00044334393800226ba1c5c00116a50e262a2909e819f0ce439d87ab0e821af439b90270772136c9cc81db258a4b1ca7380cf24590a56000829486a303e42574349829251e21a0c01f219504960928a028677068c5fe4337ab1a0c1c33d89b0856706a419b839301460aca19bc2f70fe2086a180d42f1ef50bfe05780d685ab25ec82142bd9896530a158d1cd131104e607c8138828305044ba42af87fa075a10fc225046e4df410f42a9806e095e68c92ab1ec509361d98fc684934fcc37e873f18dd091e1dc800c8073167c01c41ed8256044a0afc4db02bd06860c7816e82573e1409592e3193504ae9718fe48237046c09581128237068403081cd237e4674a98886d2dd613e4ac793c10235068690c81a1237e16d20d0d531022644143488f3c82bb283c4a091db13dd0236131808c82b303e42fe412baa623e12076c0010a3d01860e6804702b2441407681350256011c0e6865902ba0efc030840082bb1a4434c868d0cae011c0008031039a016c252800d2a623e84240815d0226018402f8f3f196a) (ReplayFast.packedGroup 6 0x22c4fa818f0162027458a8a5106ba4f7a04ec06301f21a243118e930c26044cab0844d09361e643cb871521324a4c049c96912ae0b9c21f835d12c625c44ae82ab291101c603a961a80670014038808b0066412423f8fd680e301c40b180330116108400289f50126053408483d509321e543bf809d01420e0ca30801081430e9c30283612332061c047409d81161084002803301260f5424c87970f860534084809d1116044a049cb4113ea004c04e808b2ace1e6c3dd809300e20d840b180a1074e02ec056801109da003205dc42d00de0022050c1bf0226221c29c864d227d00260888008813b01c41b081630066022c21089f504420e2c1e28443037e181404e808b044206fc939879b0d860eac05080d300de000c86e80d08143044c4fa808b037e49cc3cd86c305ea0d84050801124e61e543bf8605075a0ee421791990c56039c19640718066022c21089f500e202ec089844f002212643ca879b0efe1b0c3dd811904420e2c1e281bf00ea038c06b83ad031e466208cc56b0a720ee4071814c817701c400281630066022c4fa83a70176110c1ea956700ea1e643cd842d0e9a1b0c3dd80ad06de038c7ab856a81770e9c03881630066022c21089f509321e643cd874d0d861eec05d83c516960424049807501c610b41b780ad102902ee045842109321e543bf80130176061c0da81bf005e0534140919881770e9c038816301760032071c07501a502ee045842109321e6c36187990e9a27d405d8221071601d430290b501ae0f94055818f016258041ff83830aca0f8419f836c8177022c21089f504862b7c2a3854b09321e6c3dd86430f321d3403a842d06de063c056960123e240ec97c4071800a058c019808b084227d414d804116e62c6c58a860500e202761d3808e812714dc2b5408f802200340f184ed011e024cb0040719636059c089853908f63f82019c9f5017600cc1218075162500ce05d806f013a00cc08c81ee8067093c05d808b01c60274019806f02320f641a280b312da4634089896b00e1038e04e80bb00de04644bc409d8066022c21080e30716053404e8345031e02cc59a918d023f3e2408940e3811600cc121845f0842458c0c7917c806700cc127409d88420e2c0a68a5923d2559a019c08b023e090c019945301460f644bc80718a725112019c08b0842001408f81d70176090c250879b0f7600cc2158113231a01c41ec896d01c625e2038c08b0842001408f81d70176090c2508797213227d40388225006602740a083ab073a0e2c2e1845f0246472435486fd043a3bb20a0c11f04860274089918d017600cc0458141166a152c9af4141a31a022c210800503ae12843cd87bb0f2e1f0c84c80bb13ea090c038845f26be190c9df854910a2215489a8547210e048c8e4859b0db9047e05d806f0233055406840e3837e152c3b8916b0ada0d1c12640d180260bdc00f825f070102ee0b3808b0176038c12780d1023201ec08941198116038cab3879b0d86034c4fa801107723f6a068c42127160f644b68979231a0342071c0bb029a07bc0aa80e308de0bda071c22101a310dc08940bb8486022c127842101a2044c9c5918d1655004e0028b3b167e090c0b380bb022604644b780131682117c9288301277e1e540628b2b0efe0f748c6838323362ce2009c1bf02ce27d43418013000a038c20e8b37023e0d2c595915901664efc0e4806f212a1134a858383067e4d0c1f983f5078e45c420b83330662437497f910a81c706fc07182b90245046608981bf0d060bbc1728b4115ee046424f93bf0f2a47a4595877f018a0f748c68383237a2ce208cc44d08a2134c59c40bb800a0e9c05d90bb08ba0bbc4b740bb837e059c4fa90c122c21e5c84c83f702ce1a0c8b19013031e01bc0a793bb12dd01ae035841280f3091c0084013800a27d40098123167e106415c8079079e21744308141162e0d6c03a955318b2294c59796df03d6085c37b86f50de61b143e987b928fa02ec2b54079967e004c0df812313ea0ae403c816681770ae42b784270c9e151c2a4815f0bbd022e0028b3a80f357bc0714013834a0a6c00281c5044203b44fa81230572004c0d2812305720a6c030c0fb1ec5004e0eb80ba800b27d4002801300ea090a009c013162500168df801300f20c9407682730026046403c8061064a03b41d380051cd6066c95740618026046407689f5008e04d4030808b067a017c1e594911005046600980ed1a6504561c8805880f300444fa401382ce090c03c811302ee4784115811906c227d402d91bf12de216c42b8b3716722cfc008824f08e606dc2df81e3064e0f7419f87410706466c00687830f0a027404f87730d860bd4009811507ce10320bbc243165601e408989f500220c9408c86770502072208cd219168101e690c8079074e207203cc079237e2cfa03cc167039a016c90c89f502ee46741278011018e0f7419295c3073610f40f881b3063e0464b44800d00f2083c1dc8d3482ef25bc0bb853908c215ac3db87c30c62048a0bbc14d02ee2cd21fbc3b900210f2e0e6811f082e4a4493085cf08ce2d821a5c34b08e508f68ae823c876f4864518439f909e292c4f44317ab26263c7b143038a4a3fb204bc717012d05fe25e84c709f613fc281817f0c71080e101812285ff017c023807901150a86a508f8a8363)) (q (ReplayFast.packedGroup 6 0x14192801108da1a141b8824f24ae0a9c9ae872f0f7615bc2a58a2080e7104c21983c080e3074448c406181b603b403084630b4a4aac14a80f701e501862d287ea804f0234450401386c2004c0308027057e4fdc07681d12a0212acb75402786c2004c03081d1049e01740378027039a016c90c80710bf231e2038c00508b228bcac883070e5a1bcc17882c900e2026c8fe4071945e384c0f5821680c3009c517836100e20014030807500e60ddc02e804705fe10144c8834f222101ce1b0806101fe01c412780ed00e501d60308071049e04d41b080ed18f601a2039cc7b04a101860308013243201c4002845900e60a9c18387310d8a093c1128027145e016c1b080ed0b6a31ec049807501c635146748cff2e5a42fa030c013243201c4002845900e60a9c183872f0f761cc4362872d0de6093c0138a2f00b60d840378c7b0126085c0de888303d65b7c03083de813702ac063927b03aa079c9b982d6812707540f3937324ae0b5a039c3610026486407681230b6a08f44d34027804e01c60e88012804f004c02d921906c203b41278005044a1a04013816700e201cc17d894f037a0c2c08687310a7214d436280d31de21a8c735407380e2004c127802702ce0014340805b24320aec19b872d0e621cbc37986c50f76026cb0581eb2dbe05d40de806080e300140dc8013049e009c0b3868106161cb439786f30f9e1eec03981eb013615bc3278071076e57dc0914071804e004c127836102ce00140dc868106161cb4379807303d6026c153809306ee017417f8c7900e1026e15d821680e700140dc868106161cbc3dd87310d8a4dccb6f828700c315bc03980d6804f059c0378005049e004c1b080ed00c20a9c050802701360d9c04e82872c16152c76e87bf031250ca04dc005054e469a013c06f00b648641b0811b057e02b4aaf8fb7004e06444c485bf013502b620f8165032208640dc8539021902860378005039a016c90c836101da01d42ea841f07d6027408d924d146e25248ed8a14813b0f748ce83bd2dc90186037801300c201d4049c013049e0d849fb807198f6495c1f54061800a018415d935d27ee1cb43e78dc5047501869fb8005049e016c1b082fb26e6216416c4013802601c40028093057647cc009807100c2093c04988b3000a075c15d93290e621b1420c807511063f2485780ab03d65b7c11a83db24ea265a049c071000a01840eb801301260adc091409386c24ca4b31809280e30d84038830d080501c604e8071054e0d8407693ce813b0d8403882a7039603b484b914d20e628d41708e7123ca048c1318f3080e30d84477836101da0bac09185b504790186174836101da018c030401386c2004c25980a100e202740918005145e0d8407682b508961cb4398874d0de61b147b182c924820cfc12a8075015a0dac1928184815b01d406b8153042d028611b80718026093c1748a2f014201c41d983bf03aa0e4c03a81b70162035c361879b05d611a2038c0a1145e01c434180ad03ce25540df9552815b02ec9b740a1945e059c0388683092e02840f3955312a90286341845f0142554c06240a185d607d2038c32914ea0b344d5854d036e480c33b82eb17b9004e5178013049e028405680b300e20bac1e981b7018229d4b788bdc80e328bc05080d126de06ec24d864d0a8a153438687950f36081c3bf86c300ea01c4a3e842d067e298405583e118120e0c3de8a7281a328bc1b080ed06520b3403a81b701ae1b043a6836f06da0c9419f8cb481832b7c05dc54d018902ce0f38955290626aa056c013084502861d983bf03aa02c403a81bf01ae1b0c3cd82eb08d5004e00983b3046e0282009c09d002608dc517959100090286a5e8004813b08dc00281c1037a0b32009ca2f013a08dc009409d8d0a0c2472e8edd0e5a0b345d886f300ea0b4a049c46d2abe28ba047cfe919ae09d4675408b96be3d1203dd6df1999018e0028095024500ce14e841b047500164fa808b006600142108243037e01ec0b3806316821144302809312de023c589841b18b203ec00181c3166e2cac2c280c10ed9023e0df8361011d024e04582430026001403d81bf168249cc3ca877f287e0f8c0499623166d024e04582430066001403d8167037e2d0493987950efe466c1c1943f0eb6101c9e182b1165501ee0b380630226024c03d8b38812700145a080630116090c0028421012647a44b7845f018a2ce4089918d0141024e928896e80c700145a0808b048606fc443864d08b50016121801305de022c002816712de1a0c03181270225018e07c86891d262ce2002c01305de022c002812305ce10ac031950b15ee059c58991470f2a1c741ae9247159d00ce121800500660bbc0eb808b012625bc229849b05ce1e543bf809d02ce02869df8b2a813b0ac44588af6812700cc00982ef01f21a240458093013a063c05983e5165a25b43418e93023d0276049801300660bbc07c86890116027474986130226558400f90a6813b018c1e28973162a2cb4341956723d20b9c1ae844505061e540918af906922b44355871d2901024e002803300260bbc0eb808b13ea027403180f90d12188c0508e930c26044cab0844d09361e643cd87150d86035405180928143018c1e28b152ace0b9c21f835d0f32048c57c8b431b6e2b4204ec0130066018c00282ef03ae) (q (ReplayFast.packedGroup 6 0xea203bc0e31e29015e024801d026a00c41b080b500be58b497d4053848a41acb1189dd2476289a024c03100de0fb4091801d009200c400e802980fa00a2024c055012a08dc002403180620124091806f00a6523c09a8257069e1c5a029c03119520074029823f08da28bc009867d05160a9c037830d0002001441b8a0480a700c4091806f04ae4b048ae404385d608dc170807500261052018c8ef003a01bc0298057074e00c4021801300ed026e14583a708da0a9c13681252432057203bc28b054e0c34002826d02e6250202bc053003a010c076801325f6017c009828b054e01bc18680050082015c39886c5216a2814073800080bf0c74091404380a60074163804301b617c407c826d058e0a54162801d025e04dc0378179073246fc04d404380a6010c091801d1bc6365c163826d058a017415387fd20d63c7490795010d2226e46c64053818202b4060801d016a03442fe8159024602ec13780cd00be1f343b0867300a602ac0914053800a01bc02982e503ae0c2c39892690daa1b1403b91df01ae06844a640d18bfa056409182e905c21e2c197831703a2594a066d259016a58e40a840c182461a9c1378374815b0074037801325f60aa415680ad141902ee00e806f093a0aa2055ce8d2d29029e09a80a08137075c072401d859e02ac04d801d016a028602e8377008e04c406a831a8127016c8af401d813601741bb80ab003a0bfc765401d824602ac0498ded04d201bc15480a7049e089400e80cd1da250246b5401d8156026c02e809300de0aa40918ded04ea09a405380a100be07ac12780050fbe007405d40a19ace291c4c98f0b01424e6c9bd4093814e024c002409b814e02ac04d80048157034405380f301ee0b24149827d2752020c0438123049e08940978135026e0a9c00296df015644948fe8235079a298c16a8545294a067c0b380c1020902ae12780f727525b7c05582a7000a01bc0b3935d033a0d0c3979727050d03de12282a7000a01bc162906b2a02510c90880ab02ce4d740ce872d04b6521411d40f381a2029c01980d1014e4ea40008013054e0d62019c05d026a0a9c002806f058a5284835825d2886540426784c1088248441ca80ab022e412c0ce803281cf017c23285b481c709a46fa40d381061194116921103fa0fe417840d18246034409a8dfc81a3048c06d81350335029e18680d100ba0ddc09181cb059e034c023831b05fe0cf40d18e1f28860354053820d035d029e03782a91ebe3c2c7a78791014e3da206ac3770062036c076843b2a5651b442440d381a2048c0698ded04ea09a406a8f0b01b63cba06ac05d01aa11048a840d59ef20b849bd40d381a20174091820d04c609bc8ae80db062637446f48f1b086a071a068c12300de0c341f6826304de03448ae80db0f1637a2068c2cf02460c3403783ed041a098c04380d1069e06ba068c31306c23c6c068823907623b5478a8d711e6e08941c740d1846e46da060c0c104ea354c6ed8dfb022a3742060cecd1dfa36cc08a8fba8177085ca8980b08167174416440b1860a4d7416840af826a02d2056c23700e9027e5058b73128206c44f3409d846e031203ec237003500fe04f82eb0d2617f4b1c8c132c3a1a4c04e85ff0b7a0d8411b80ad00fa02840488a470a52031403794ef049632f401f84ed03b60ce482f8ec3036e02c406b87370a9a19dc35f90270909027611b80ad00fa028404880c5062201bc17581d10d2600bc01c807529de092c65e809d16e6059c27681db0cee06dc8f491d524a22b72056c0752549027e349823719ea153cafe817f040901f61868d6680ab093c00dc2e903a2031423682eb015e02cc00d894f12760154517807d05c224f203ec5c10a9a1a0c17c860707e1015600d82e908da074417580af05f606fc062854d129e221c4c480b312761a0c17c869305c200e414a803d050a17fc49e8261075e25244a285bd0c0e1c7c8fd894b089a0e1a00dc1d105d602cc05780c5003606ec23686830a9a0ba451780ad05d202ec236854d06c202c4060845f24a206c473c93c51c6a1e5429a809f00aa01f485086af287a08a2060c46d0d06153417c89e30b8203043ca879b070a1eec32140c188da49a48a340bb837611b42a680bb0fc242843da8e8a817711b4341854d015b07e420582fd0b8202b43ca83ef05c20b7a057c0c5015e02ce1608074815f086c23682e9129a02c42a682e10246277c2368a410cee086c0db89eb292e581c0a4923d007228ca056d0c108d9028e93787310d8a1a14057814724de1cc436286d50d0a028c08080ae814b370c6e8820f19a9028676f8e2d041a3a1a04ec803005e32f41b0836302da3ab47a7820d1cbd01d608e81cb027a41cc12982e9194900f6050800301b6028401e824f0d260b0c0918209046500f6030809d06f600f406d946d075e02842868225046e01d4748908306a61a240598533015a0a7c82180a50792497401483211a62084c7b040b381b601d404e946d0a1a144c0ee80adad92453411a4075813a01841bd803d01b651b41d7850d2e124f7c9e490df00c201d201ec09d075e036c289806103a21a44083803d049e0fec1bd93df21d1028609f809d81b6018401880b50246020c1e18047222e47d4119409b81be024e15a812280eb120c33c406180ea09fc030408d80ce04fa03ac30d00c2) (ReplayFast.packedGroup 6 0x72c189803902d9019600e8123002e009c009824f18f616c408780cb07910106008812300c2022ca4780808023004402080ed0bb21104094806107a208941d38123011201941d383d1044a0044030812901da1764020812301120c3400282a702ce4d7439787bb0e621d8c39386850bda005c0b383c9030601a41c4856e8113005c7908df710f6385470582490c5e3532020c44101da04a403083d1002e007409194af0082019663d938f2c45010600b801d090d00461e8801118f60104064830d000a0a9c066816726ba1cac3e187310e4e005c00e83c9078611341c1833500ca2dcc0b3868505e2187c0c590ed0112042c0d381970b2a18b45fe40899306466c5ba4041819a0f440088c7b061a005c16482bd2086384c2eb80c70aca022400e814f000a0a9c0b3935d0e561f0c39886d502460f241e189bb089a427c1c18b730316010487680b9123203fc3e5958b028a1bbc0b7898081732dcc5bc859d017103361e8801118f6007400980c92dd5032e0098065002e5ae2044c4ab011103260339623011300c4064406581f20222008c3d1061a0a9c00e8011266e0194065800502ce4d7439887630e4e048c00b83c900d2060c0cd40cb8246007407c82ef0d1203049079697211e172492b8d7f019501961868005054e0074008933702ce4d7439887630e4e0f4400b82c9029e0194034c2f10c3e2dcc0b383c324ae0e0c0c5917912fa466c5b34065a48248640324011861a0f441538011003a01a2008c32524ae0044065c167000a0a2c9b28a048193048c060c0171bc502ee240921908f902de9f98ede815b005c7a382631e2d01de03b80171bc23bfa055c4b51a99029600b8f1504d63e9a04cc0171ff1023e00b8ff48117005c81840879db24fcc7a34083802e00741338097030243e41cf4081802e1c5cb4c407d802e16d4900863b05de19b4609407784c609a46f6405f802e00740814035a43200d425140538cae196453f8120802f005c02f8123061a014c94b405f80be005e2c380172c3a03e4900405f80be005c127807d05260a441478077009603bc074884d18d248d4099819280ef017c03e828f0246005c030801d1ffe02040fb81e9058a1ba400986b300ed020600e805f049e01f41478291000a0a9c091801700c209d4010846d237204ec11a81b50a8a361203ec005054e005c83582c9288656ac017801f088e070c0e69561178a1fc408b40779c160074b9686631d99017e091801701324a5a02bd07320a9008600e80a48033067c01e8440802f0064077801d00421ff4332830d049e005c2dd924320d6510c16484c905ca0b9c87087cb215608c4061828913521a441be93371afe005200bc019000600641a7801700420c34127828f2dbe0014153812301fe09140588133058a1cb4387827900ae067c219938708ae0b9c1188289061e4c24ac183a10255015e01082a7061a093c14796df058a004c027835880430064010805385c208dc03a924280430064091800500a6400c2dd924309921304173802100ae00f4207405786c2050c00e85fd2252025467a80568043048c0b485fd00420254ac58f7880a7093c00c801d01de017c029843104021da4027803d00d61002029c01d229a014a02fc24f000a007400c812301de017c0f5822d045e10c414c86730caa05f40bd8199036a01dc9e4949b056a42bc7af9441035a5a4a03bc0050246025420089530415017e12796df00be036c076946d1a39017e1ab92b3003a33d499b957103320a92026c01d1a32300c02b804d1ac633dc0678cfa80af007468c8e0f101a3a62029c2350cce41e2027c01d07010086091801d137e09c47b140198032015c00e81290702015c18680190252032400e802100264ea448c841100a5008602b830d049e00640948587019200742f8804f29424b2cad593fd2d7e0084172813b18f642340e6933700a7537c00a404f858a015a026c01d2afe386c6774019809e015c091830d009a0d84029824f000a0894179805f1c1e083c132801880a701341b08057061a013c091801d06fa42a402f8e0f041e01da026c057061a013c091805300fa093c002804d00be0894179820f003219d422a401980325c846a58dd30492371a00cc2751ad23b3c00c8e8880fb014c0b38057061a013c09182a7048a017c707820f049e00149ae872d0e2a01dc62f828f215208b42628adb24762da203bc01d03ee315c6e8405f849e089402f405380ae0c34027812300a603b4127804d044a017c1b4820f058a56ac83582ed1b9d017e00e808f19721fa439b902727e6332c13a8d0080a700741818da1137e0ee4a17805306d23832029c01d2e59013e02b812300ee050c040805306c2017c16e880d009e336c03e4081861a048c03b820f049e0c74132807c80a7015c02f804d861a0a9c0768005058a0134058929f00a501f675382751b9501de00e8cd104ea349a02bc01d027d012600e808a8063179c07c8de6803b012409a8031010e0c34127801d047e015c27580d30102179c1e0855f2375015e00e8061009204d405b8122803b0124186824f0062020c097805701b6034c00e82c900ee01ec1bc4077819216d200ec049061a093c00e803100ae034c1cc80db026a021c097836102460b1407c80d90be217ac17883f9242202fc4268231210241b4ad590d901fa01dc97d83a70196)))) (q (q (ReplayFast.packedGroup 6 0x24429484ed0e6e3b0c0b190270c46087c026400780220024003801d027e0ff400f914329de5bac010800d001608dc17082eb03a2006c7b9400d8246002400b801d1a32098c042400b800a06a4004801d07fa11b409181d305ba01fc006800b21da06f490c8159129a28fc05140218246002400392fb140600a402a8225046e0094002401f801200ac008c009003a0d3400381230102022c8a1804919ea5bac0268225046e001415a8f771dbe529c027400d88da1a1416e807f00a206f401696ef2381002609180090022007c0948061061a093c0038017015200848918355003a003403c8e72801b089400e807b001a01641248e72804304b4099830d0152093c00b82c9086601cc25e802124320bc430f802303e2056c1d181ec80470bc4aa193cb06750086076830d059201841278021045a10940358297004d008600b801d2dbe384caa180c30acd007e01a801f00220c341278225000a00241538007002e00740018133025a5bac058872d0e2a008407c85f10bd600e401196750c3e30f48954021803a5bac186824f044a077c0f082c921960ed401880208073005c89181df03c20a9c003801d004207ac803837d0ff22d641468ad8806b00440018009003e0294186824f000e00d4b3a83b5007208b43e5843d017500e600e94ff07724b9201ac0070225007e00880072286023c25580ff061a093c00282a7002e000c033950101620b2439886d5006a007c01c844d134251ac1204039802e026473b83bb1b4100d6001804b24320bc430f80bb24320bc4251803500a607fc1f4401f80ce58a2008c01100c204a400f4011802200240608595061a001c00b801d2372437401c80f92246015c07d866f00b6036422694bf00f23f9202bc30d049e00141538017003a0bc45fe861f0c06198411a900700be0df45b9815710e500e600e80c123720c34127801705920474aa18031884a0a5c2954011800e030401884eb061a093c00b801d068246e486e866f006a34ac00882c901f212347084011861a0474aa1842504020a5c1c686b68013048c00e800900c2300c094814303ca1b84813846d054e0c34002824f26ba1cbc3dd822508da005c23a856b27e60162004c0070022089c00480610252048c00fc0171e4238541868e0b049e09ac11280ab00d10026004800700230c3400e96eb0702026c50140098246001c0048031061a540400e90dd054e0044017801f2aaa070c0068d2b0566285a008c2a7003a053c038800d05662872004c017283d001e003801106c20e9c0048039007a00a403294f30091013e50380e0807300441b08007001200e4091808b01fe010400b801d000643540268237211e41f408e818d070201ac5fe404d80ae093a020c1e1003a03741358271009900e6004800700220d841d392fb00aa089411b80050246009604a80ad1ae6508485e80868013001c00e808d00c2001c00e800919ea0184091808b010201f490085b5045e1922004c01100aa08dc0028123012a0cc400480312196485c8ce83971539002609180610101001e0048471001200942fa8011220a0c3400e825f074e048c00383d1044a04a403480170072008c30f8373135236249ee94668073143428985f50bda065418c8d170bc10096003804f0021008600e911f1f2653fc98592e4800f0024003801106c20e9c19880610bb2048c0ef81e1054e007418683d1000a089403380c101f217c42dc8c13084a447ca7f92e500423b04012852927e64d7487286fd0e6205ac35d877d0f3a30348a3842880130024091800703be07840088361074e0c341e88225007204a4054804100d60bc4165803706561cdc813800d1b5a016600b8ed304d63bd2020c3a7024600241e88225007204a40348433033e0c3405482c9023a09f400381df03c200441b08017003a0e64aa195251c2601040d180bf0cbe2ff487986232c8a0e9403d832b0e6e1cec37687ab0112083c02c8ce08113005c00e80891a7e3abc75f87911d29022699594e71d0501ee00b801d1c6609ac72c4069802e3c846fb887b1c2a382c13582491a990106aa180c3199900e60088009009d009e18782da80130044198806102460c341e882c9023a00e401380c0800f00441b083a725f6001c1638037003a002400b8061003e00bc1988351032e2ff41919664800f00441b083a725f600dc008833100c2015411b82c9023a08945178123074e00e400380278006009a01cc2c90b6a18ec1918f330165001e00b881b1e42382c2ce8006804f018408e8017003a04cc8fc908f045a01ec1bf4007802e21ec0038e14802300740208c03024600441d38017004e059c01c81e100d2176403280db0e2e025c133839f0922038439b87410e7a1cec81386bd0ef61eac03b93f3258e3034a738301085101de00b87171dc609ac768406583c200746018049069a00fc1958005049e1cdc15a8225204e0192034c12303c2007460180ed009233d41a6832b0e6e409c034823700af007486a81cb00ad01a6076824f141a0894032c0b71eed00e60138041024600441d38017003a4bec1cf807701b6000c86a803901f2438c5fe81d1013d00e600881230082009c1d392fb002e0e7c86583c8804f01040918011002e007400980390302165406d80dd004e07ec80340398082048c008803901b6020a01cc0130246005c00e802700ca) (ReplayFast.packedGroup 5 0x2417582e905c202740e59653008a00bc01f825901b6029c10140098296000c02e837700de002c0008009008e019c05082ff2c720102004c0070016048c000800324b2003400480f902b251b407a8150801b0b940e1921b1885002600282f10596005415a802900220aa2003c00900160004003813e8013002c00080030012011c03380a1067a32d2004c0b50011002e00781d10006003402e800f002603b403780010126002a008c02b21ae009a007c0030026059c00680ed00de048c000800f0b0a496400582e905d616041708043013a072c01d89651602359c401876d135a05ac8fd83d6801728340a5800a801f000c477800d801a000c076400d8026000c000800d141a005a006c00121aa000c8398043013a072c01c400780ce001a005c3650052009c503802a8003002406d8003088203b41118061024602a4162800b00ba04d48ad825d00020044a008dbc8017002403080db0286000c07682230152048c0028441054e02c4006872d0e5e1c3c3dd800b01fe008401181d90afa00dc003801f062a1f440b387370d0a5c6c2b7400b80c20d7c16280a90006048c00594af03e621b2001c009000600f400d82eb0246003c00c809d008a01b200dc009000600f400d806301bd006e0918009000600f40308361003a00a406d8e4d0035000e1868009015e0134001804d004a00242f680ff054e048c00280b10e5a1c3c01182450a2600c407580f102961094016872f0f761f2c68b804b05ce058409c40318a2614342f6831913520dcc1784025809a03fc153812300120014058872d0e1e008c122814b00c24eb4096802505c600d470980310acd009607f800501621cb438780210de607ac035802528a1013600480a90012018402681ab000a048c1b0800b8252018400582a701621cbc3dd82c52b56059c4d486850a8a15ba026c1230592047471081d7001204a40308361029606ac00593a9054e00148dc80330a8a36140b3404b82ce052c1718033017a151480d4039807233d2024c245004501161128074808331a4062403b844a4a9201cc22520a900d6aa180c4800f001c5d04033846a0312018c0c3018900b611880c48057001c6ab4029800e392a013c0071c51009600382148047001c13b4021800e09ea00fc00719c5007604a80048037001c002824f012a08947258e291aae084472093f30df205c200bc0071c85004611f8135007600cc005400d800e5a22005c007039e37dc70a887b00160ce4311873705e2409c9a4400b800e073c6fb8e1510f60ee4a5440099cd6001e0918009002e0074003806101b6060404b839f02863c84022808304ce01dc02083b90672)) (q (ReplayFast.packedGroup 2 0x33dc06e90390c4a16f41f840058012001c005812302960014001816700020ebc1fe90d5229a04fc15780ff230a1cb4387800d01f20564a3680f500650036002801517fa0ad4024400980160004001805d00120a8c90c869100b6041c0e89639075e0a8454d814b067600ca004c00300ba001c00581230002) (q (ReplayFast.packedGroup 1 0x4864348805b020e07441d790d5027e08245fe40038012000c00381670016048c000800505d60ba41708b73013a594c33b82f9008a153401f80db2db6) (ReplayFast.packedGroup 0 0x400580090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31940 : (runProg 6 (evenMask 217) (s31940,get4 s31940 0) p31940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h52 h76 h82 h84 h86 h88 h90 h94 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R Z5267 u84 84),Z961,Z961⟩,⟨(R Z2134 u106 106),(R (R Z6042 u70 70) u85 85),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3123 u108 108),(R (R Z7152 u40 40) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4622 u42 42) u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1344,(R Z5521 u90 90),Z1344,Z1344⟩,⟨(R Z2399 u106 106),(R (R Z6575 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3271 63),(R Z7295 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z465,Z4855,Z465,Z465⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5668,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6792 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z7569,Z3536,Z3536⟩⟩,⟨⟨(R u94 Z713 94),Z5152,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5792,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2940 113),(R Z6993 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,(R Z7739 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4342 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2259,(R Z6152 u108 108),Z2259,Z2259⟩,⟨Z3175,(R Z7184 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z260,(R (R Z4668 u42 42) u106 106),Z260,Z260⟩,⟨Z1390,(R (R (R Z5552 u42 42) u90 90) u106 106),Z1390,Z1390⟩,⟨(R Z2479 u40 40),(R (R (R Z6644 u40 40) u52 52) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3319,Z7342,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4883 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u84 84),Z6828,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3593,Z7604,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5176 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,Z5814,Z1920,Z1920⟩,⟨(R Z2986 u42 42),(R (R (R (R Z7019 u40 40) u52 52) u70 70) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3764,(R Z7763 u52 52),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4444 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5309 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2340,Z6260,Z2340,Z2340⟩,⟨(R Z3224 u118 118),(R Z7228 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4762,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1426 76),(R Z5573 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2527 113),(R Z6721 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,(R (R Z7389 u52 52) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5063 u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1770,(R (R Z5737 u42 42) u106 106),Z1770,Z1770⟩,⟨(R Z2778 u22 22),(R Z6877 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3641,(R (R Z7645 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5223 u84 84) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5844 u42 42) u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3832,(R (R (R Z7800 u40 40) u52 52) u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4539,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,Z5479,Z1287,Z1287⟩,⟨Z2368,Z6428,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7264 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4806 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5617,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2549 49),(R Z6755 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R (R Z7432 u85 85) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z669,(R (R Z5120 u42 42) u106 106),Z669,Z669⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R u127 Z2849 127),(R (R Z6916 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3684,(R (R Z7669 u40 40) u104 104),Z3684,Z3684⟩⟩,⟨⟨Z879,(R Z5245 u84 84),Z879,Z879⟩,⟨Z2029,(R Z5956 u70 70),Z2029,Z2029⟩,⟨Z3094,Z7097,Z3094,Z3094⟩,⟨Z3875,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5271 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2198,Z2198⟩,⟨(R u63 Z3139 63),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z185 76),Z4646,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1363,(R Z5534 u90 90),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6603 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7306 u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4861 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1629 u30 30),(R (R Z5690 u42 42) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2678,(R (R Z6811 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3555,Z7574,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5158 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1894,(R (R Z5798 u42 42) u106 106),Z1894,Z1894⟩,⟨(R u113 Z2952 113),(R (R Z6998 u52 52) u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3741,Z7744,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4378 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6188 u82 82),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3194,(R (R Z7190 u82 82) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z272 u22 22),Z4686,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1395,(R Z5556 u90 90),Z1395,Z1395⟩,⟨(R Z2504 u104 104),(R (R (R Z6648 u40 40) u104 104) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,(R (R Z7363 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4888 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1734 u42 42),Z5724,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2707 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R (R Z7614 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R (R Z5820 u42 42) u106 106),Z1929,Z1929⟩,⟨(R Z2990 u42 42),(R (R (R Z7028 u52 52) u70 70) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3810,(R Z7774 u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4488 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,(R Z5427 u90 90),Z1238,Z1238⟩,⟨Z2345,(R Z6276 u108 108),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R Z7235 u52 52) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z349,Z4767,Z349,Z349⟩,⟨(R (R Z1442 u84 84) u90 90),Z5587,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6731 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7394,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z621 15),(R Z5067 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R (R Z6884 u70 70) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,Z7651,Z3649,Z3649⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5227 u84 84) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5848 u42 42) u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3049 127),Z7055,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3854,(R Z7811 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4546,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1296,(R (R Z5489 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2377,(R (R Z6468 u40 40) u104 104),Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5623,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2570 113),(R (R Z6761 u52 52) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R (R (R Z7461 u40 40) u85 85) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z682,Z5138,Z682,Z682⟩,⟨Z1833,(R (R Z5768 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2859,(R Z6931 u70 70),Z2859,Z2859⟩,⟨Z3699,(R Z7675 u52 52),Z3699,Z3699⟩⟩,⟨⟨(R Z889 u22 22),(R Z5249 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2104 u42 42),Z5980,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3099,(R Z7104 u52 52),Z3099,Z3099⟩,⟨Z3880,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4174,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,(R Z5277 u84 84),Z978,Z978⟩,⟨(R Z2236 u108 108),(R Z6098 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7167 u52 52),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4657 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1370,(R Z5538 u90 90),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7328,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4866,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5708,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2685,(R Z6816 u118 118),Z2685,Z2685⟩,⟨Z3569,(R (R Z7590 u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u15 Z735 15),Z5164,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1901,Z5803,Z1901,Z1901⟩,⟨(R u113 Z2958 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3746,(R (R Z7750 u40 40) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4394 u42 42) u90 90) u106 106),Z35,Z35⟩,⟨(R u88 Z1165 88),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2318,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2318,Z2318⟩,⟨(R Z3203 u30 30),(R Z7215 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z308 15),Z4714,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z5563 u90 90),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6672,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R (R Z7377 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z602 76),Z4899,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1750,Z5729,Z1750,Z1750⟩,⟨(R u113 Z2743 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R (R Z7624 u52 52) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z755 79),Z5192,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,Z5833,Z1933,Z1933⟩,⟨(R Z3012 u106 106),(R (R (R Z7034 u52 52) u70 70) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3817,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4521,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1259,Z5459,Z1259,Z1259⟩,⟨Z2351,(R (R (R Z6323 u40 40) u85 85) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4773 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1468 u30 30),Z5603,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2536 113),Z6738,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7411 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),Z5091,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,⟨(R u63 Z2824 63),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3661,(R Z7658 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5231 u84 84) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2002 u40 40),(R (R Z5852 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3057 127),(R Z7065 u52 52),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3861,(R (R (R Z7820 u40 40) u52 52) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z147,Z4574,Z147,Z147⟩,⟨Z1303,(R (R Z5493 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2384,Z6536,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R (R Z7284 u52 52) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4828,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5636 u42 42) u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2609 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,(R (R (R (R Z7471 u40 40) u52 52) u85 85) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z695 u30 30),Z5142,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1847,(R (R Z5772 u42 42) u106 106),Z1847,Z1847⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z6968 u52 52) u70 70),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3716,(R Z7681 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z925,(R Z5259 u84 84),Z925,Z925⟩,⟨Z2109,(R (R Z6003 u40 40) u104 104),Z2109,Z2109⟩,⟨Z3110,(R Z7116 u118 118),Z3110,Z3110⟩,⟨Z3886,(R (R Z7848 u108 108) u118 118),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z5281 u84 84),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2241,(R (R Z6142 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7176 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4661 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R (R (R Z5544 u42 42) u90 90) u106 106),Z1381,Z1381⟩,⟨(R Z2475 u40 40),(R (R Z6639 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3300 127),Z7333,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4872,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5715,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),(R (R Z6822 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3582,Z7596,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5172 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z5810,Z1911,Z1911⟩,⟨Z2969,(R (R Z7014 u70 70) u118 118),Z2969,Z2969⟩,⟨Z3760,(R Z7757 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4418 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5303 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2328,(R (R Z6222 u52 52) u82 82),Z2328,Z2328⟩,⟨Z3215,(R (R Z7222 u82 82) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z331 79),Z4757,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1409,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2522 49),(R Z6713 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3375,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5059 u84 84) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1761,(R (R Z5733 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2767,(R Z6871 u52 52),Z2767,Z2767⟩,⟨Z3633,(R Z7631 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z761 15),(R Z5213 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1943,(R (R Z5840 u42 42) u106 106),Z1943,Z1943⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7041 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3828,(R Z7790 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4526 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1282 u90 90),Z5463,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7256 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4777 u42 42) u84 84) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1480 94),Z5608,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2541,Z6747,Z2541,Z2541⟩,⟨Z3460,(R Z7424 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,Z5755,Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R (R Z6907 u70 70) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z7665 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),Z5869,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3071,(R (R (R Z7075 u40 40) u85 85) u104 104),Z3071,Z3071⟩,⟨Z3868,(R (R (R (R Z7824 u40 40) u52 52) u104 104) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4595 u42 42) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1311 u30 30),Z5508,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2394,(R (R Z6544 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u63 Z3267 63),(R Z7289 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4849,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5658,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6778,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R Z7482 u85 85) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z704,Z5147,Z704,Z704⟩,⟨(R (R Z1865 u104 104) u108 108),Z5784,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2912,(R (R Z6979 u52 52) u70 70),Z2912,Z2912⟩,⟨Z3726,(R Z7686 u52 52),Z3726,Z3726⟩⟩,⟨⟨Z940,(R Z5263 u84 84),Z940,Z940⟩,⟨Z2128,(R Z6024 u118 118),Z2128,Z2128⟩,⟨Z3119,(R (R Z7138 u40 40) u104 104),Z3119,Z3119⟩,⟨Z4014,(R (R Z7852 u52 52) u118 118),Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5268 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2135,(R Z6050 u70 70),Z2135,Z2135⟩,⟨Z3124,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z176 76),Z4634,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1345,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1345,Z1345⟩,⟨(R Z2400 u106 106),(R (R Z6576 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3272 63),(R Z7299 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4856,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1606,(R (R Z5673 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6806,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R (R Z7571 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u94 Z716 94),Z5153,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3737,Z7740,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4343 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R Z5288 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6168,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3177,(R (R Z7186 u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z262,(R (R Z4670 u42 42) u106 106),Z262,Z262⟩,⟨Z1392,(R Z5553 u90 90),Z1392,Z1392⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6645 u40 40) u104 104) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3321,(R (R Z7355 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4885 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5721,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R (R Z6841 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3595,(R (R Z7605 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5177 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,Z5815,Z1922,Z1922⟩,⟨Z2987,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),Z2987,Z2987⟩,⟨Z3765,(R Z7764 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5311 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2342,(R (R Z6266 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,(R Z5576 u90 90),Z1427,Z1427⟩,⟨(R u113 Z2528 113),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R (R Z7390 u108 108) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z5064 u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨(R Z2779 u22 22),Z6880,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3642,(R Z7647 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5224 u84 84) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5845 u42 42) u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3036 63),(R (R Z7050 u52 52) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3847,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4541,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1290,(R (R Z5481 u42 42) u106 106),Z1290,Z1290⟩,⟨(R Z2369 u42 42),(R Z6432 u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3255 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1530 94),(R (R Z5618 u42 42) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R Z7433 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨Z1820,Z5760,Z1820,Z1820⟩,⟨(R u127 Z2850 127),(R Z6920 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R (R (R Z7670 u40 40) u52 52) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R Z885 u22 22),(R Z5246 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2083,(R Z5962 u82 82),Z2083,Z2083⟩,⟨(R Z3095 u52 52),Z7098,(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨Z3876,(R (R Z7829 u40 40) u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4158,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R Z5273 u84 84),Z969,Z969⟩,⟨Z2214,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4650 u42 42) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1364,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6604 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7320,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4862,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5691 u42 42) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2679,(R Z6813 u108 108),Z2679,Z2679⟩,⟨Z3561,(R Z7575 u52 52),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z730 15),Z5159,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,(R (R Z5799 u42 42) u106 106),Z1896,Z1896⟩,⟨(R u113 Z2953 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3742,(R Z7746 u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4379 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R Z6200 u82 82),Z2295,Z2295⟩,⟨Z3198,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z300,Z4690,Z300,Z300⟩,⟨Z1396,(R Z5558 u90 90),Z1396,Z1396⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6650 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3326,(R Z7365 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z593 76),Z4893,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1735,(R (R Z5725 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2717 49),Z6855,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3615,(R (R (R Z7615 u40 40) u52 52) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),Z5188,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1930,(R (R Z5821 u42 42) u106 106),Z1930,Z1930⟩,⟨(R Z2991 u42 42),(R (R Z7031 u52 52) u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3813,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4514,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1239,(R (R Z5436 u42 42) u106 106),Z1239,Z1239⟩,⟨Z2347,(R Z6288 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z353,(R (R Z4770 u84 84) u90 90),Z353,Z353⟩,⟨Z1447,Z5598,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6733 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R Z7395 u52 52) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),(R Z5068 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1796,Z5746,Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z6885 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R (R Z7653 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1977,(R (R Z5849 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z7058,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3858,(R Z7813 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1297,(R (R Z5490 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2378,(R Z6482 u52 52),Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R (R (R (R Z7275 u40 40) u52 52) u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4821 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5633 u42 42) u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2575 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R (R (R Z7468 u40 40) u85 85) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z689,Z5139,Z689,Z689⟩,⟨(R (R Z1841 u40 40) u52 52),(R (R Z5769 u42 42) u106 106),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6959 u70 70),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3701,(R Z7676 u118 118),Z3701,Z3701⟩⟩,⟨⟨Z917,(R Z5254 u84 84),Z917,Z917⟩,⟨(R Z2105 u42 42),Z5992,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3101,(R Z7105 u118 118),Z3101,Z3101⟩,⟨Z3881,(R (R Z7834 u52 52) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4210 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R (R Z5278 u42 42) u84 84) u106 106),Z984,Z984⟩,⟨(R Z2237 u108 108),(R Z6104 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7171 u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4658 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R Z5539 u90 90),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7329 u52 52),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4867,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5710 u42 42) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2687,Z6817,Z2687,Z2687⟩,⟨Z3572,(R Z7592 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5165 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1905,Z5804,Z1905,Z1905⟩,⟨Z2961,(R (R (R Z7009 u40 40) u70 70) u104 104),Z2961,Z2961⟩,⟨Z3756,(R (R (R Z7751 u40 40) u52 52) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,(R Z5299 u84 84),Z1174,Z1174⟩,⟨Z2319,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2319,Z2319⟩,⟨Z3209,(R Z7217 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z309 15),Z4718,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R Z5565 u90 90),Z1403,Z1403⟩,⟨(R u49 Z2514 49),(R (R Z6678 u52 52) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z603 76),Z4900,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1751,Z5730,Z1751,Z1751⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R Z6866 u40 40) u52 52) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3619,(R Z7626 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5208 u84 84) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,Z5835,Z1934,Z1934⟩,⟨(R Z3013 u90 90),(R (R Z7035 u52 52) u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3823,(R (R Z7781 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4522,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1273,Z5460,Z1273,Z1273⟩,⟨Z2352,Z6402,Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4774 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z5604,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2537 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5095 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,Z5751,Z1800,Z1800⟩,⟨(R u63 Z2826 63),(R (R Z6898 u52 52) u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z7659,Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5232 u84 84) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,Z5853,Z2015,Z2015⟩,⟨(R u127 Z3061 127),(R Z7066 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3862,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z153,Z4586,Z153,Z153⟩,⟨Z1304,Z5501,Z1304,Z1304⟩,⟨Z2388,(R (R Z6541 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3264,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z446 65),Z4829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5637 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6774 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z696 u30 30),Z5143,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1848,(R (R Z5773 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u88 Z2892 88),(R Z6972 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3719,(R Z7682 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z926,(R Z5260 u84 84),Z926,Z926⟩,⟨Z2121,(R (R Z6004 u40 40) u104 104),Z2121,Z2121⟩,⟨Z3112,(R (R Z7130 u40 40) u104 104),Z3112,Z3112⟩,⟨(R Z3994 u90 90),(R (R Z7849 u52 52) u118 118),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4238 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,(R Z5282 u84 84),Z1037,Z1037⟩,⟨Z2247,(R (R Z6143 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3164 127),(R Z7178 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4662 u42 42) u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,(R Z5545 u90 90),Z1382,Z1382⟩,⟨(R Z2476 u40 40),(R (R Z6640 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3316,(R (R Z7336 u40 40) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4874,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),(R Z6824 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3585,(R (R Z7598 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5173 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z5811,Z1912,Z1912⟩,⟨Z2972,(R (R (R Z7016 u40 40) u70 70) u104 104),Z2972,Z2972⟩,⟨Z3761,Z7758,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4426,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5304 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2329,(R Z6232 u82 82),Z2329,Z2329⟩,⟨(R u94 Z3216 94),(R Z7223 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z334 79),Z4758,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1412,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2524 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7382 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5060 u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1762 u106 106),(R (R Z5734 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2775 u22 22),Z6873,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3635,(R Z7632 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1944,(R (R Z5841 u42 42) u106 106),Z1944,Z1944⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7043 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3829,(R Z7795 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4527 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u90 90),Z5464,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2362,(R (R Z6422 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u127 Z3251 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4780 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1483 94),(R (R Z5610 u42 42) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2546 49),(R Z6751 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,(R (R (R Z7427 u40 40) u85 85) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z658 79),(R Z5111 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,Z5756,Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,Z7666,Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5238 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),Z5870,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3074,(R (R Z7079 u52 52) u85 85),Z3074,Z3074⟩,⟨Z3871,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4596 u42 42) u106 106),Z164,Z164⟩,⟨(R Z1314 u30 30),(R Z5510 u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2395 u106 106),Z6548,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3268 63),(R (R (R Z7290 u52 52) u82 82) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4850,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5659,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6781 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R Z7485 u85 85),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z707 94),Z5148,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5785,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z7687 u118 118),Z3729,Z3729⟩⟩,⟨⟨Z941,(R Z5264 u84 84),Z941,Z941⟩,⟨(R Z2130 u106 106),Z6026,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3120 u108 108),(R Z7142 u52 52),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4022 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z5269 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2189,(R Z6062 u70 70),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z178 76),Z4638,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1351,(R Z5532 u90 90),Z1351,Z1351⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R (R Z7300 u40 40) u85 85) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4857,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5688 u42 42) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),Z6808,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z7572,Z3542,Z3542⟩⟩,⟨⟨(R Z719 u70 70),Z5155,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1873,(R (R Z5796 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2946 113),(R Z6995 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3738,(R (R Z7741 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4370 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R Z5291 u84 84),Z1129,Z1129⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6184 u82 82),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3182,(R Z7187 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4672 u42 42) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,(R Z5554 u90 90),Z1393,Z1393⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6646 u40 40) u104 104) u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3323,(R Z7359 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4886 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,Z5722,Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R Z6845 u52 52),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R (R Z7612 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z749 79),Z5179,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R (R Z5818 u42 42) u106 106),Z1923,Z1923⟩,⟨(R Z2988 u42 42),(R (R (R Z7021 u40 40) u70 70) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3773,(R (R Z7766 u52 52) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R Z5423 u90 90),Z1235,Z1235⟩,⟨Z2343,(R (R Z6268 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R (R Z7233 u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4765,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1430 76),(R Z5581 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2529 113),(R (R Z6728 u52 52) u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7391 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z618,(R Z5065 u84 84),Z618,Z618⟩,⟨Z1783,Z5743,Z1783,Z1783⟩,⟨Z2806,(R (R Z6881 u52 52) u118 118),Z2806,Z2806⟩,⟨Z3645,(R Z7649 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5225 u84 84) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5846 u42 42) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3037 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3848,(R (R Z7802 u40 40) u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1291,Z5486,Z1291,Z1291⟩,⟨(R Z2370 u42 42),Z6448,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3256 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4815 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5621,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2551 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R (R (R Z7446 u40 40) u85 85) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z676,Z5128,Z676,Z676⟩,⟨Z1822,(R (R Z5761 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u127 Z2852 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3688,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3688,Z3688⟩⟩,⟨⟨(R Z887 u22 22),(R Z5247 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2095,Z5968,Z2095,Z2095⟩,⟨(R Z3096 u52 52),(R (R Z7100 u40 40) u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨Z3878,(R (R (R (R Z7830 u40 40) u52 52) u104 104) u118 118),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4162 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R Z5275 u84 84),Z972,Z972⟩,⟨Z2215,(R Z6078 u70 70),Z2215,Z2215⟩,⟨Z3149,(R (R Z7164 u52 52) u108 108),Z3149,Z3149⟩⟩,⟨⟨Z194,(R (R Z4652 u42 42) u106 106),Z194,Z194⟩,⟨Z1366,(R Z5536 u90 90),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6631 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z7322,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4863,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5692 u42 42) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2681,Z6814,Z2681,Z2681⟩,⟨Z3564,(R Z7576 u118 118),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z731 15),Z5160,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1899,(R (R Z5800 u42 42) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2955 113),(R Z7001 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3743,(R (R Z7748 u40 40) u104 104),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4382 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2303,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2303,Z2303⟩,⟨(R Z3200 u30 30),(R (R (R Z7199 u52 52) u82 82) u85 85),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),Z4703,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1398,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7367 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z594 76),Z4896,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1736 u42 42),Z5727,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z753 79),Z5189,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,(R (R Z5822 u42 42) u106 106),Z1931,Z1931⟩,⟨Z2992,(R (R Z7032 u70 70) u118 118),Z2992,Z2992⟩,⟨Z3814,(R (R Z7778 u40 40) u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4518,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1241,(R (R Z5447 u42 42) u106 106),Z1241,Z1241⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z7237 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z354,(R Z4771 u84 84),Z354,Z354⟩,⟨Z1464,Z5599,Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z6735,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7396 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R Z5069 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1797,Z5747,Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z6888 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R Z7655 u108 108),Z3654,Z3654⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5229 u84 84) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1999 u40 40),(R (R Z5850 u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3051 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3859,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z139,Z4554,Z139,Z139⟩,⟨Z1298,(R (R Z5491 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2382,Z6490,Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4822 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1542 94),(R (R Z5634 u42 42) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6763 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3498,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z692 u30 30),Z5140,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5770 u42 42) u106 106),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6964 u40 40) u70 70) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3703,Z7677,Z3703,Z3703⟩⟩,⟨⟨Z922,(R Z5255 u84 84),Z922,Z922⟩,⟨(R Z2107 u42 42),Z5996,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3106,(R (R Z7111 u40 40) u104 104),Z3106,Z3106⟩,⟨Z3882,(R (R (R Z7846 u52 52) u108 108) u118 118),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4214 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5279 u84 84),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R Z2238 u108 108),Z6120,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7172 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4659 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1375,(R Z5541 u90 90),Z1375,Z1375⟩,⟨Z2454,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z7330 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4869 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5712,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2690,Z6819,Z2690,Z2690⟩,⟨Z3575,(R Z7594 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z741 15),Z5167,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1906,Z5805,Z1906,Z1906⟩,⟨Z2965,(R Z7010 u70 70),Z2965,Z2965⟩,⟨Z3758,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4398 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1181 u85 85),(R Z5301 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2326,(R Z6212 u82 82),Z2326,Z2326⟩,⟨(R u94 Z3210 94),(R Z7218 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z320 15),Z4722,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R Z6688 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R (R Z7379 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z605 76),Z4901,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1759 u106 106),Z5731,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2755,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2755,Z2755⟩,⟨Z3620,(R Z7627 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z5209 u84 84),Z758,Z758⟩,⟨Z1941,(R (R Z5838 u42 42) u106 106),Z1941,Z1941⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7037 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3826,(R Z7784 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4523,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1274,Z5461,Z1274,Z1274⟩,⟨Z2356,Z6404,Z2356,Z2356⟩,⟨(R u127 Z3248 127),(R Z7253 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4775 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z5605,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),(R Z6745 u52 52),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R (R Z7420 u52 52) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z648 79),Z5100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z5752,Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R (R Z6904 u70 70) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,(R (R Z7660 u40 40) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5234 u84 84) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z5865,Z2016,Z2016⟩,⟨(R u127 Z3062 127),Z7067,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3864,(R (R Z7822 u40 40) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,Z4590,Z160,Z160⟩,⟨Z1308,Z5504,Z1308,Z1308⟩,⟨Z2389,(R (R Z6542 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u63 Z3265 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4831 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5648,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6776 u52 52),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,(R (R (R Z7473 u40 40) u85 85) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z697 u30 30),Z5144,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1854,Z5779,Z1854,Z1854⟩,⟨(R u88 Z2903 88),(R Z6974 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3721,Z7684,Z3721,Z3721⟩⟩,⟨⟨Z934,(R (R (R Z5261 u42 42) u84 84) u106 106),Z934,Z934⟩,⟨Z2122,Z6008,Z2122,Z2122⟩,⟨Z3115,(R Z7134 u52 52),Z3115,Z3115⟩,⟨Z3998,(R Z7850 u52 52),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4242 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R Z5283 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2248,(R (R Z6144 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u127 Z3165 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z249,(R (R Z4663 u42 42) u106 106),Z249,Z249⟩,⟨Z1388,(R Z5547 u90 90),Z1388,Z1388⟩,⟨Z2477,(R (R (R Z6642 u40 40) u52 52) u104 104),Z2477,Z2477⟩,⟨Z3317,(R Z7338 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4876 u42 42) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5717,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u84 84),(R Z6826 u52 52),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3589,(R Z7600 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5174 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,Z5812,Z1918,Z1918⟩,⟨Z2978,(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),Z2978,Z2978⟩,⟨Z3762,(R (R Z7760 u52 52) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5307 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨(R u94 Z3219 94),(R (R Z7224 u52 52) u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z335 79),Z4760,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1417 u12 12),(R (R (R Z5570 u42 42) u90 90) u106 106),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u113 Z2525 113),(R Z6718 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7383 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5061 u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1763 u106 106),(R (R Z5735 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2776 u22 22),(R (R Z6875 u52 52) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3637,Z7643,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z766 15),(R Z5218 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1955,(R (R Z5842 u42 42) u106 106),Z1955,Z1955⟩,⟨Z3018,(R Z7044 u82 82),Z3018,Z3018⟩,⟨Z3830,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4537,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u90 90),(R (R Z5466 u42 42) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2363,(R (R Z6423 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3252 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4782 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1492,Z5613,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6752 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R Z7429 u85 85) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z659 79),Z5116,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,Z5757,Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R (R Z6913 u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3682,(R (R Z7667 u40 40) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z5871,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3087,(R Z7081 u85 85),Z3087,Z3087⟩,⟨Z3873,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4606,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,(R Z5511 u90 90),Z1341,Z1341⟩,⟨(R Z2396 u106 106),(R Z6552 u108 108),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3269 63),(R (R Z7291 u52 52) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z455,(R (R Z4852 u42 42) u106 106),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5660,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R (R Z7487 u52 52) u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u94 Z709 94),Z5149,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1868 u108 108),(R (R Z5789 u42 42) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2921 49),(R Z6981 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3730,Z7733,Z3730,Z3730⟩⟩,⟨⟨Z943,(R Z5265 u84 84),Z943,Z943⟩,⟨(R Z2131 u106 106),Z6028,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3121 u108 108),Z7144,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4024 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4134 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5270 u42 42) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2191,(R Z6064 u70 70),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R (R (R Z7155 u40 40) u52 52) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z182 76),Z4642,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1362,(R Z5533 u90 90),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6602 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7304 u52 52) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4858,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5689 u42 42) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2645,Z6809,Z2645,Z2645⟩,⟨Z3553,(R Z7573 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z726 15),Z5156,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1893,(R (R Z5797 u42 42) u106 106),Z1893,Z1893⟩,⟨(R u113 Z2947 113),(R Z6997 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3739,Z7742,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4377 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1142,Z1142⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6186 u82 82),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3188,(R (R Z7189 u82 82) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R Z270 u22 22),Z4678,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R Z5555 u90 90),Z1394,Z1394⟩,⟨(R Z2503 u108 108),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,Z7361,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4887 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1733 u42 42),Z5723,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2706 49),Z6847,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),Z5183,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1924,(R (R Z5819 u42 42) u106 106),Z1924,Z1924⟩,⟨(R Z2989 u42 42),(R (R Z7025 u70 70) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3774,(R Z7767 u52 52),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4486 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1236,Z1236⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z7234 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4766,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),(R Z5583 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2530 113),(R Z6730 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z7392 u52 52),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1787,Z5744,Z1787,Z1787⟩,⟨(R u63 Z2808 63),(R Z6882 u52 52),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,(R Z7650 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5226 u84 84) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z5847 u42 42) u106 106),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z3045 127),(R Z7053 u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3849,(R Z7806 u118 118),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4543,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1292,(R (R Z5488 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2376,Z6458,Z2376,Z2376⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4817 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5622,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2569 113),(R Z6760 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7452 u85 85),Z3493,Z3493⟩⟩,⟨⟨Z680,(R (R Z5131 u42 42) u106 106),Z680,Z680⟩,⟨Z1827,Z5763,Z1827,Z1827⟩,⟨Z2855,(R (R Z6929 u52 52) u70 70),Z2855,Z2855⟩,⟨Z3697,(R (R Z7672 u40 40) u104 104),Z3697,Z3697⟩⟩,⟨⟨Z888,(R Z5248 u84 84),Z888,Z888⟩,⟨Z2096,Z5978,Z2096,Z2096⟩,⟨(R Z3097 u52 52),(R Z7102 u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩,⟨Z3879,(R (R (R Z7831 u40 40) u52 52) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4164 u42 42) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R Z5276 u84 84),Z973,Z973⟩,⟨Z2229,(R (R Z6096 u70 70) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z7166 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4656 u42 42) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1369,(R Z5537 u90 90),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6632 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4864,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1645 94),Z5700,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2684,(R Z6815 u52 52),Z2684,Z2684⟩,⟨Z3566,Z7588,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z732 15),Z5161,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,(R (R Z5801 u42 42) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2956 113),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3745,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4390 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2316,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2316,Z2316⟩,⟨(R Z3201 u30 30),(R (R Z7201 u82 82) u85 85),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),Z4710,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1399,(R Z5562 u90 90),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7368 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z599 76),Z4898,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1737 u42 42),Z5728,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2738 113),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R (R Z7617 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z754 79),Z5190,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,Z5832,Z1932,Z1932⟩,⟨Z3002,(R Z7033 u70 70),Z3002,Z3002⟩,⟨Z3816,(R (R (R Z7779 u40 40) u52 52) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z88,Z4520,Z88,Z88⟩,⟨Z1242,(R (R Z5457 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2350,(R (R (R Z6322 u40 40) u85 85) u104 104),Z2350,Z2350⟩,⟨(R u63 Z3241 63),(R Z7248 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z364,(R Z4772 u84 84),Z364,Z364⟩,⟨Z1465,(R (R Z5601 u42 42) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6736,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7397 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R Z5072 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z5748,Z1798,Z1798⟩,⟨(R u63 Z2823 63),(R Z6891 u70 70),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3656,(R Z7657 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5230 u84 84) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2001 u40 40),(R (R Z5851 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3056 127),(R Z7063 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3860,(R (R Z7819 u40 40) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4564 u42 42) u106 106),Z141,Z141⟩,⟨Z1302,(R (R Z5492 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2383,Z6492,Z2383,Z2383⟩,⟨(R u127 Z3261 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5635 u42 42) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2594,Z6769,Z2594,Z2594⟩,⟨Z3500,(R (R (R Z7470 u40 40) u85 85) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5141 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5771 u42 42) u106 106),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6967 u70 70),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3706,(R (R Z7679 u52 52) u108 108),Z3706,Z3706⟩⟩,⟨⟨Z924,(R Z5258 u84 84),Z924,Z924⟩,⟨(R Z2108 u42 42),(R (R Z6002 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3108,(R Z7115 u52 52),Z3108,Z3108⟩,⟨Z3885,(R (R Z7847 u52 52) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4222 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5280 u84 84),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z2240 u108 108),Z6124,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7175 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4660 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R Z5542 u90 90),Z1376,Z1376⟩,⟨Z2467,(R (R Z6638 u40 40) u104 104),Z2467,Z2467⟩,⟨(R u127 Z3299 127),Z7331,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4870,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5713,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2694,Z6820,Z2694,Z2694⟩,⟨Z3579,(R Z7595 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z742 79),Z5168,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1907,Z5807,Z1907,Z1907⟩,⟨Z2966,(R Z7012 u70 70),Z2966,Z2966⟩,⟨Z3759,(R (R Z7753 u40 40) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4406 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5302 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2327,(R (R Z6216 u82 82) u108 108),Z2327,Z2327⟩,⟨(R u94 Z3213 94),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4751 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2518 49),(R Z6706 u52 52),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R (R (R Z7380 u40 40) u52 52) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z608 76),Z4903,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1760 u106 106),(R (R Z5732 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2764,(R (R Z6868 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3632,(R (R Z7630 u52 52) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z760 15),(R Z5211 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R (R Z5839 u42 42) u106 106),Z1942,Z1942⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7038 u82 82) u85 85),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3827,(R (R Z7788 u52 52) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4525 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1280,Z5462,Z1280,Z1280⟩,⟨Z2357,Z6412,Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R (R Z7254 u52 52) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4776 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),Z5606,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2540 113),(R Z6746 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7422 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z656 79),(R Z5104 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R (R Z5754 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R (R Z6905 u70 70) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7662 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2022,Z5866,Z2022,Z2022⟩,⟨(R u127 Z3063 127),(R Z7069 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3866,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4594 u42 42) u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1309 u30 30),Z5506,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2390,(R (R Z6543 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z7287 u52 52) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4836,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5656 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6777 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3514,(R (R (R Z7480 u52 52) u85 85) u108 108),Z3514,Z3514⟩⟩,⟨⟨(R u94 Z703 94),Z5145,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1860,Z5782,Z1860,Z1860⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z6975 u40 40) u70 70) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3725,(R (R Z7685 u52 52) u118 118),Z3725,Z3725⟩⟩,⟨⟨Z938,(R Z5262 u84 84),Z938,Z938⟩,⟨Z2125,(R Z6012 u108 108),Z2125,Z2125⟩,⟨(R Z3118 u108 108),Z7136,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z4006,(R Z7851 u118 118),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4341 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),(R Z5284 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2250,Z6148,Z2250,Z2250⟩,⟨(R u127 Z3166 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z258,(R (R Z4666 u42 42) u106 106),Z258,Z258⟩,⟨Z1389,(R Z5551 u90 90),Z1389,Z1389⟩,⟨(R Z2478 u40 40),(R (R (R Z6643 u40 40) u52 52) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3318,(R Z7341 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4881,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5718 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u84 84),(R Z6827 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3591,(R Z7602 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5175 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,Z5813,Z1919,Z1919⟩,⟨Z2980,(R (R (R Z7018 u40 40) u70 70) u104 104),Z2980,Z2980⟩,⟨Z3763,(R Z7762 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4442 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5308 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2338,Z6256,Z2338,Z2338⟩,⟨(R u94 Z3222 94),(R (R Z7225 u82 82) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4761 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1420 u12 12),(R (R (R Z5571 u42 42) u90 90) u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2526 113),(R Z6719 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7386 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5062 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1765,(R (R Z5736 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2777 u22 22),(R (R Z6876 u108 108) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3639,Z7644,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5222 u84 84) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5843 u42 42) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3024 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3831,(R (R Z7799 u40 40) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4538,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),(R (R Z5474 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,(R (R Z6424 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z7262 u52 52) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,(R Z4783 u84 84),Z406,Z406⟩,⟨(R Z1499 u85 85),Z5615,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2548 49),(R Z6754 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R (R Z7431 u52 52) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z660 79),Z5117,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z5758,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R (R (R Z6914 u52 52) u70 70) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3683,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3683,Z3683⟩⟩,⟨⟨Z878,(R Z5243 u84 84),Z878,Z878⟩,⟨(R Z2028 u104 104),Z5872,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3093 u52 52),Z7095,(R Z3093 u52 52),(R Z3093 u52 52)⟩,⟨Z3874,(R (R (R Z7827 u40 40) u52 52) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4610,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1343,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1343,Z1343⟩,⟨(R Z2397 u106 106),(R Z6564 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z459,Z4854,Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5665 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6790 u52 52) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z7568,Z3525,Z3525⟩⟩,⟨⟨Z710,(R (R Z5150 u42 42) u106 106),Z710,Z710⟩,⟨(R (R Z1869 u104 104) u108 108),Z5790,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2932 49),(R Z6992 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,(R (R Z7734 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z960,(R Z5266 u84 84),Z960,Z960⟩,⟨(R Z2133 u106 106),(R Z6030 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3122 u108 108),(R (R Z7145 u40 40) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31940 ok31940)
