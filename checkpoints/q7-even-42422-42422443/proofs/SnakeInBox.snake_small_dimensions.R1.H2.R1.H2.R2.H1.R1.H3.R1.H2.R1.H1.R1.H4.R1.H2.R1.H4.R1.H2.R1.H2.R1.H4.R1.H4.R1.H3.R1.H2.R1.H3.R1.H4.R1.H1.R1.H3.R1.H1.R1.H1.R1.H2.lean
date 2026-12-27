import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s14067 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 972888582535069752) (lf 155655) (lf 155655)) (lf 15101190289) (lf 3522863) (lf 136347495596104)) (node (lf 3959660571) (lf 68725987057749) (lf 3309923) (lf 7784923144)) (node (lf 12282355879) (lf 7718199347) (lf 10201137176) (lf 945859281344233484)) (node (lf 103916399648939) (lf 8658067577) (lf 138550948364346) (lf 909824986230177828))) (node (node (node (lf 5033271307) (lf 972892981521170502) (lf 5033271307) (lf 5033271307)) (lf 1786067) (lf 3473729) (lf 14496292876)) (node (lf 85837127663781805736280084) (lf 1827031) (lf 3342709) (lf 103361341259784)) (node (lf 16040452263) (lf 66528440393833) (lf 100066027552796) (lf 115456506216460)) (node (lf 138551150198940) (lf 3187075) (lf 15033172040) (lf 118760543928356))) (node (node (node (lf 1224996691971784716) (lf 111058459787338) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 135804250415255) (lf 3457359) (lf 111058459811914)) (node (lf 1564833) (lf 6912794663) (lf 10469269532) (lf 7785512968)) (node (lf 1540274) (lf 8389615675) (lf 85767007830044) (lf 7784923156)) (node (lf 1630279) (lf 3490065) (lf 138552290541646) (lf 6980075556))) (node (node (node (lf 3691175955) (lf 7785513052) (lf 3691175955) (lf 3691175955)) (lf 138003407855819) (lf 3391835) (lf 7784726536)) (node (lf 6510092321) (lf 16175194319) (lf 113259361976336) (lf 14495809548)) (node (lf 66524279136281) (lf 17181941948) (lf 131953073193006) (lf 945866977925742612)) (node (lf 99740291179273090748661770) (lf 3522847) (lf 927837185985019950) (lf 118758665158698)))) (node (node (node (node (lf 4764803079) (lf 945857084602859576) (lf 4764803079) (lf 4764803079)) (lf 16107962512) (lf 3359031) (lf 1117024657037197388)) (node (lf 12550643867) (lf 68725987057693) (lf 3178861) (lf 93464662720520)) (node (lf 1400875) (lf 1675407239156768852) (lf 117657945423896) (lf 909835981346619404)) (node (lf 9224227824150620029098) (lf 8658034801) (lf 688192) (lf 97863783039012))) (node (node (node (lf 42333143932939) (lf 118760544239686) (lf 42333143932939) (lf 42333143932939)) (lf 64327672045589) (lf 3162439) (lf 108858027065364)) (node (lf 103364831715482) (lf 12987084341976450695200) (lf 3506553) (lf 118761349333000)) (node (lf 1974447) (lf 13872528070710259515448) (lf 10469605404) (lf 14496464908)) (node (lf 516143) (lf 3260675) (lf 13825065036) (lf 108859436351524))) (node (node (node (lf 1319057) (lf 115455700992082) (lf 1319057) (lf 1319057)) (lf 123709622509721) (lf 3195219) (lf 7248609375)) (node (lf 1826971) (lf 1621361843598311496) (lf 83572547584016) (lf 108856348934156)) (node (lf 93696104730989123407855638) (lf 2072701) (lf 1134992876326453276) (lf 97863783038996)) (node (lf 98531217785703672605851654) (lf 3277077) (lf 136353804124246) (lf 7785480228))) (node (node (lf 14429905047) (lf 999919527894007962) (lf 3342685) (lf 14495678472)) (node (lf 10805780625) (lf 1974385) (lf 131951059927056) (lf 7784923148)) (node (lf 1515703) (lf 974959) (lf 12214403126) (lf 115455969345556)) (node (lf 1786059) (lf 3260709) (lf 1116992771199696950) (lf 891810588928819250)))) (node (node (node (node (lf 40133315338247) (lf 118759604781112) (lf 40133315338247) (lf 40133315338247)) (lf 63228026183699) (lf 3522871) (lf 6375505928)) (node (lf 15944730714125) (lf 68725718491165) (lf 3441009) (lf 97863783038984)) (node (lf 1523883) (lf 8121147479) (lf 136349643374616) (lf 108858631045132)) (node (lf 1548349) (lf 8657969217) (lf 16107044928) (lf 101161244229668))) (node (node (node (lf 3154255887) (lf 108858899759174) (lf 3154255887) (lf 3154255887)) (lf 1761367) (lf 3539273) (lf 6376095780)) (node (lf 221207) (lf 1153045214564909216) (lf 3375485) (lf 14496268296)) (node (lf 63225610002451) (lf 140754200477880) (lf 123155772080156) (lf 7785480204)) (node (lf 11806208975238779568160) (lf 3350935) (lf 15033172044) (lf 111057654333476))) (node (node (node (lf 5570207763) (lf 14496366684) (lf 5570207763) (lf 5570207763)) (lf 123159866687640) (lf 3342675) (lf 2416017416)) (node (lf 2214830097) (lf 62129722712141) (lf 702640712344371216) (lf 6979485708)) (node (lf 7010591510958326464662) (lf 68727329235005) (lf 102266258800686) (lf 101162049536020)) (node (lf 1687751) (lf 3490073) (lf 138553095848026) (lf 891803991859052582))) (node (node (lf 18143619751945) (lf 53332555816989) (lf 3440993) (lf 97859890610184)) (node (lf 319523) (lf 1657395039200723052) (lf 85772107743256) (lf 891810587452260364)) (node (lf 16711622839) (lf 2105583) (lf 131953610063926) (lf 7785480212)) (node (lf 59929625468941) (lf 3211559) (lf 117653516156992) (lf 945853785531105330)))) (node (node (node (node (lf 1188989885655097350) (lf 972886383780216892) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 102158438020456222074355730) (lf 3350935) (lf 6375505932)) (node (lf 33537050976269) (lf 778327) (lf 3539313) (lf 101162317971464)) (node (lf 11142328850567594852366) (lf 16712130743) (lf 1008889885857677336) (lf 111057654333452)) (node (lf 68723839311901) (lf 17249050849) (lf 13825065032) (lf 118759872757796))) (node (node (node (lf 13892722831) (lf 118760812544074) (lf 13892722831) (lf 13892722831)) (lf 12618104422856248573974) (lf 3342667) (lf 108858027245638)) (node (lf 86441664369572614215221262) (lf 7449944167) (lf 3506557) (lf 7248510984)) (node (lf 12483739827) (lf 140754200232120) (lf 819740898920677404) (lf 111055640756244)) (node (lf 11806492703664705568800) (lf 3375377) (lf 117661569302606) (lf 115456506216484))) (node (node (node (lf 1243039678521843730) (lf 14496465000) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 51133398278219) (lf 3424599) (lf 14495612936)) (node (lf 4362346521) (lf 1957999) (lf 102264245534736) (lf 101158828146700)) (node (lf 9076653868811560468630) (lf 17181942010) (lf 113261375242286) (lf 118760543928340)) (node (lf 1663051) (lf 3490077) (lf 136355548954736) (lf 118758396756006))) (node (node (lf 101165808427158) (lf 68725718605901) (lf 3539297) (lf 14495809544)) (node (lf 19596091426) (lf 2105585) (lf 95667712540696) (lf 945857082320945164)) (node (lf 16711622809) (lf 2056383) (lf 12482838586) (lf 91265639432228)) (node (lf 13893198023) (lf 3309867) (lf 5637767240) (lf 7748524324844804292664))))) (node (node (node (node (node (lf 155659) (lf 945857082992246840) (lf 155659) (lf 155659)) (lf 16107962574) (lf 3162419) (lf 1135043453861691464)) (node (lf 6107144219) (lf 53332555767837) (lf 3342691) (lf 91265639432200)) (node (lf 12215238823) (lf 68727597867093) (lf 10201169944) (lf 118759872757772)) (node (lf 103916399648923) (lf 8658067569) (lf 589888) (lf 945853783786012708))) (node (node (node (lf 2885804043) (lf 945864779573641286) (lf 2885804043) (lf 2885804043)) (lf 64327672045651) (lf 3506497) (lf 6980100108)) (node (lf 85837127663781805736280076) (lf 1827023) (lf 3252619) (lf 108857825738760)) (node (lf 131403384971431) (lf 70926621122665) (lf 102265050841116) (lf 14496268300)) (node (lf 532543) (lf 3219847) (lf 16107044936) (lf 108857825738788))) (node (node (node (lf 1224996691971784712) (lf 111057923014730) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 9076798002144061472918) (lf 3490127) (lf 115455969452114)) (node (lf 1269911) (lf 62129454243913) (lf 10469531676) (lf 2416082956)) (node (lf 1540280) (lf 16980599003) (lf 85767544700956) (lf 891803990382395412)) (node (lf 47834058006599) (lf 3522833) (lf 16107044948) (lf 7248511012))) (node (node (node (lf 5838921751) (lf 7785513064) (lf 5838921751) (lf 5838921751)) (lf 120410684874907) (lf 3490139) (lf 2416082952)) (node (lf 10805813401) (lf 16175194287) (lf 9664364560) (lf 6174310412)) (node (lf 66524816023577) (lf 1056879) (lf 136351119769646) (lf 111056849027092)) (node (lf 99740291233316286277107722) (lf 3178789) (lf 100060390490166) (lf 93465468436522)))) (node (node (node (node (lf 2617368583) (lf 118759604584504) (lf 2617368583) (lf 2617368583)) (lf 1728595) (lf 3408183) (lf 1135026961187029076)) (node (lf 14698127515) (lf 68725718556749) (lf 3244397) (lf 93465736462344)) (node (lf 10994736874783047434250) (lf 2023543) (lf 119856968712216) (lf 945864778902454284)) (node (lf 9224227824150620029082) (lf 8658034785) (lf 14362001472) (lf 891813885987192868))) (node (node (node (lf 42333143965709) (lf 118760544305222) (lf 42333143965709) (lf 42333143965709)) (lf 1531287651155091538) (lf 3211591) (lf 111057050353684)) (node (lf 12617752730) (lf 1585337444088922144) (lf 3539321) (lf 115454895603720)) (node (lf 1974417) (lf 13872528070710259417144) (lf 113260167282716) (lf 6980075532)) (node (lf 1564859) (lf 3285391) (lf 688204) (lf 945866977925742628))) (node (node (node (lf 1543675923) (lf 115455969427538) (lf 1543675923) (lf 1543675923)) (lf 136903762043033) (lf 3227987) (lf 7785480287)) (node (lf 1237135) (lf 7315742795) (lf 684626312492679184) (lf 111055640625164)) (node (lf 93696104730989123407757334) (lf 68727732084845) (lf 9298140883638609985564) (lf 891813885987192852)) (node (lf 98531217821732469624815622) (lf 3293461) (lf 138552827412566) (lf 7785512996))) (node (node (lf 117659959230615) (lf 1126021967331868826) (lf 3318163) (lf 6174179336)) (node (lf 15100813465) (lf 62129856946281) (lf 136349106503696) (lf 118758396182540)) (node (lf 12416639129) (lf 115457138689183988937637950) (lf 113261912113206) (lf 6980075540)) (node (lf 59929625469003) (lf 3309861) (lf 5100863552) (lf 891810590002561074)))) (node (node (node (node (lf 40133852209159) (lf 101162049830968) (lf 40133852209159) (lf 40133852209159)) (lf 102158438020456222141603906) (lf 3277113) (lf 6376095752)) (node (lf 51131384569883) (lf 105181121531399715726983244) (lf 3457393) (lf 945857082320945160)) (node (lf 12483674283) (lf 8121147447) (lf 138548666662936) (lf 108858899480588)) (node (lf 35738222026781) (lf 8657838145) (lf 16643981376) (lf 101162049536036))) (node (node (node (lf 5301739535) (lf 108859436630086) (lf 5301739535) (lf 5301739535)) (lf 12618104422856248672326) (lf 3162443) (lf 7248273444)) (node (lf 221199) (lf 942183) (lf 3391869) (lf 14496399368)) (node (lf 11289920813158002606098) (lf 1153058410315055288) (lf 131951865233436) (lf 101158828146708)) (node (lf 11806492703664705601592) (lf 3211529) (lf 16107044940) (lf 111058459639844))) (node (node (node (lf 46731190542357) (lf 14496399452) (lf 46731190542357) (lf 46731190542357)) (lf 136354006220952) (lf 3391829) (lf 97859890413576)) (node (lf 4362346525) (lf 68727060930637) (lf 9297861653864642740240) (lf 7247921164)) (node (lf 9076653869361651925158) (lf 68726792364093) (lf 11677466670) (lf 101162317971476)) (node (lf 1753287) (lf 3522841) (lf 131956428636256) (lf 891803992932794406))) (node (node (lf 31337759285257) (lf 51133398294605) (lf 3473761) (lf 101158828146696)) (node (lf 352291) (lf 1657395039200723048) (lf 702645109048705048) (lf 945853783786012684)) (node (lf 136901614297241) (lf 2105535) (lf 136351656640566) (lf 7785512980)) (node (lf 1695823) (lf 3309863) (lf 131948912148544) (lf 118759201931314)))) (node (node (node (node (lf 1006739467) (lf 891816087560699964) (lf 1006739467) (lf 1006739467)) (lf 14631485651) (lf 3375425) (lf 6375637004)) (node (lf 51129237020685) (lf 778319) (lf 3178869) (lf 101162854842376)) (node (lf 11142328850567594819598) (lf 16577650871) (lf 83567984574488) (lf 115454895603724)) (node (lf 12685107357) (lf 17249018097) (lf 688200) (lf 103360267517988))) (node (node (node (lf 13892968591) (lf 118760812675146) (lf 13892968591) (lf 13892968591)) (lf 119311441748167) (lf 3359055) (lf 108858899685446)) (node (lf 1319067) (lf 7047274567) (lf 3383707) (lf 7785381896)) (node (lf 12685090995) (lf 8389615731) (lf 85766739329052) (lf 6174310420)) (node (lf 581699) (lf 3408145) (lf 123159127523406) (lf 14496268324))) (node (node (node (lf 1243039678521868309) (lf 14496465004) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 104575551798932480008470554) (lf 3473751) (lf 6174113800)) (node (lf 6509830169) (lf 7584211023) (lf 9664200720) (lf 103358119837708)) (node (lf 1515577) (lf 140754468946108) (lf 11677630510) (lf 108857825738772)) (node (lf 50033081294923) (lf 3359007) (lf 138554572243056) (lf 91266445180966))) (node (node (lf 118759605084310) (lf 51133398229021) (lf 3162467) (lf 6174310408)) (node (lf 1368103) (lf 7852679251) (lf 100065759117336) (lf 118759604289548)) (node (lf 1531963) (lf 2023663) (lf 113262180548666) (lf 91267250044964)) (node (lf 16040714439) (lf 3359023) (lf 119852807848008) (lf 972886383511781432))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 945857083797553208) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15034073232) (lf 3309875) (lf 123151745450060)) (node (lf 3959644179) (lf 68725987057741) (lf 3178857) (lf 91266713174024)) (node (lf 1515687) (lf 1675405039932162132) (lf 113259898847256) (lf 103360267517964)) (node (lf 138001394393267) (lf 8658067553) (lf 622656) (lf 97862709297188))) (node (node (node (lf 2885902347) (lf 945864781184254022) (lf 2885902347) (lf 2885902347)) (lf 51132995624981) (lf 3522881) (lf 7785406476)) (node (lf 103364831715482) (lf 1843297) (lf 3424633) (lf 108858899480584)) (node (lf 8781505959233624260750) (lf 66528306077753) (lf 10469507100) (lf 14496366604)) (node (lf 516155) (lf 3227907) (lf 16643981384) (lf 108858631045156))) (node (node (node (lf 1224996691971768328) (lf 111058459885642) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 9076798001593970114710) (lf 3539279) (lf 14496399455)) (node (lf 1269903) (lf 66528037642313) (lf 589891) (lf 97859890479116)) (node (lf 1499191) (lf 16980598971) (lf 981870486714122268) (lf 91266713174036)) (node (lf 56630687899719) (lf 3178773) (lf 16643981396) (lf 7785381924))) (node (node (lf 12282175639) (lf 138003407855771) (lf 3277149) (lf 101158828015624)) (node (lf 10805813393) (lf 16040714415) (lf 117657408552976) (lf 6979616780)) (node (lf 1405158271937331224) (lf 1007735) (lf 138550143057966) (lf 111057922768916)) (node (lf 14631420107) (lf 3195173) (lf 100060658925622) (lf 93466273841194)))) (node (node (node (node (lf 4765048839) (lf 118759604682808) (lf 4765048839) (lf 4765048839)) (lf 50033618231379) (lf 3424567) (lf 9150666047623862812768)) (node (lf 14698373275) (lf 51132995575837) (lf 3285391) (lf 118759201587208)) (node (lf 10994736881380117200906) (lf 8121147507) (lf 123155503644696) (lf 118760543928332)) (node (lf 9224227824150619963546) (lf 8658034753) (lf 14630469696) (lf 945857082320945188))) (node (node (node (lf 1207006482650996746) (lf 108858631225414) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1531274456545771540) (lf 3293511) (lf 6980100116)) (node (lf 12617777309) (lf 17248821465) (lf 3187075) (lf 115455969345544)) (node (lf 16107552912) (lf 136905775325369) (lf 10469670940) (lf 7785381900)) (node (lf 1564855) (lf 3293443) (lf 14362001484) (lf 118760812396580))) (node (node (node (lf 1812111379) (lf 115455969525842) (lf 1812111379) (lf 1812111379)) (lf 136904298930329) (lf 3277139) (lf 7785513055)) (node (lf 8191210140627507527822) (lf 7315742763) (lf 8264825971336519286800) (lf 115454224007180)) (node (lf 93696104730988573316399126) (lf 68727329366109) (lf 9298275991627431346204) (lf 909828284765110292)) (node (lf 98531217821735768159698950) (lf 3326229) (lf 131956025983066) (lf 801732000385220646))) (node (node (lf 1253401) (lf 1126021967331803290) (lf 3375457) (lf 7247921160)) (node (lf 15100813457) (lf 13577380161132323242088) (lf 138548129792016) (lf 91266713174028)) (node (lf 16711622839) (lf 2105595) (lf 12214501430) (lf 7248510996)) (node (lf 51132458688525) (lf 3326245) (lf 5637734464) (lf 7748542335944778924082)))) (node (node (node (node (lf 40133852274697) (lf 101162318364728) (lf 40133852274697) (lf 40133852274697)) (lf 102158438002440724053245970) (lf 3359035) (lf 7248535560)) (node (lf 18143888187405) (lf 794719) (lf 3482023) (lf 118759604289544)) (node (lf 1433647) (lf 7986667575) (lf 819738700165857304) (lf 108859436351500)) (node (lf 68723839311931) (lf 17249050873) (lf 16912449600) (lf 101162854842404))) (node (node (node (lf 3154239495) (lf 945866978596896842) (lf 3154239495) (lf 3154239495)) (lf 12617996332616565440534) (lf 3244363) (lf 7248535588)) (node (lf 188431) (lf 942187) (lf 3416479) (lf 14496464904)) (node (lf 11289920815357025861650) (lf 136905708208312) (lf 136349911810076) (lf 103358119837716)) (node (lf 96718788228421268288241696) (lf 3293449) (lf 16643981388) (lf 115454895603748))) (node (node (node (lf 1243008891927830546) (lf 14496464988) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 136354476007576) (lf 3424597) (lf 101158827950088)) (node (lf 6509830173) (lf 1639371844329750604) (lf 95667175669776) (lf 7784792076)) (node (lf 9076653869361651925142) (lf 114852675792889672658288700) (lf 11677532206) (lf 101162854842388)) (node (lf 57729259986953) (lf 3244315) (lf 136354475212896) (lf 972888581327110182))) (node (node (lf 10330428900450345598996) (lf 68725718605909) (lf 3490145) (lf 108856349065224)) (node (lf 417827) (lf 1657395039200706664) (lf 8264843990133075312664) (lf 97864319909900)) (node (lf 1515673) (lf 2056439) (lf 138550679928886) (lf 891803990382395428)) (node (lf 12322920488879339945998) (lf 3326247) (lf 136347495530560) (lf 97863514947634)))) (node (node (node (node (lf 1812045835) (lf 118759873118268) (lf 1812045835) (lf 1812045835)) (lf 14631485651) (lf 3408193) (lf 108858027065356)) (node (lf 51131384569877) (lf 1843423) (lf 3277173) (lf 118759872757768)) (node (lf 11745452199) (lf 136356019486902) (lf 1116976278525280280) (lf 115455700910092)) (node (lf 16980091067) (lf 17249018081) (lf 14362001480) (lf 103361341259812))) (node (node (node (lf 1187857) (lf 118760812740682) (lf 1187857) (lf 1187857)) (lf 135804250415315) (lf 3408207) (lf 108859436556358)) (node (lf 1319063) (lf 7047274535) (lf 3506559) (lf 7248609288)) (node (lf 12617973938) (lf 8389615723) (lf 1008892084880932892) (lf 6979616788)) (node (lf 614467) (lf 3440913) (lf 131955220676686) (lf 14496366628))) (node (node (node (lf 3691192343) (lf 7248609372) (lf 3691192343) (lf 3691192343)) (lf 104576584825608357357961242) (lf 3539287) (lf 6979420168)) (node (lf 4362346513) (lf 7584210991) (lf 9664266256) (lf 108856349065228)) (node (lf 35737953558553) (lf 140754468946108) (lf 117659421818926) (lf 108858899480596)) (node (lf 58829174317131) (lf 3440927) (lf 138555109113976) (lf 91267250487334))) (node (node (lf 972878685320454294) (lf 68725718605853) (lf 3195235) (lf 6979616776)) (node (lf 10847144907794593103878) (lf 7852679219) (lf 102264782405656) (lf 101161244229644)) (node (lf 94905178124558541550665754) (lf 1958079) (lf 123157785346106) (lf 93464662720548)) (node (lf 8781650092016033906830) (lf 3457327) (lf 136347495530568) (lf 891813889074315320))))) (node (node (node (node (node (lf 2617319431) (lf 945857084065988664) (lf 2617319431) (lf 2617319431)) (lf 16107815056) (lf 3326259) (lf 138546787287116)) (node (lf 85232590957988797898440714) (lf 53332555702301) (lf 3211625) (lf 828755793682972680)) (node (lf 1507494) (lf 1675407238955417684) (lf 10201235480) (lf 103361878130700)) (node (lf 7010609527555859234970) (lf 8658067521) (lf 13825065024) (lf 97863514603556))) (node (node (node (lf 42332338626571) (lf 118760544108614) (lf 42332338626571) (lf 42332338626571)) (lf 64327135158293) (lf 3547567) (lf 6375637012)) (node (lf 10738704538) (lf 1585337444088922204) (lf 3449251) (lf 111057922768904)) (node (lf 1433745) (lf 13872528070710259515496) (lf 10469572636) (lf 14496399372)) (node (lf 516151) (lf 3252619) (lf 16912449608) (lf 108858899480612))) (node (node (node (lf 1187983) (lf 118761349513298) (lf 1187983) (lf 1187983)) (lf 136904298930391) (lf 3162451) (lf 6980100188)) (node (lf 1564827) (lf 1621357445551800392) (lf 5637767203) (lf 101158828015628)) (node (lf 65424633258023) (lf 16846119099) (lf 1116978477548503068) (lf 91267250044948)) (node (lf 47833655336967) (lf 3195157) (lf 131955757547606) (lf 7248609316))) (node (node (lf 14429659287) (lf 1126021967331868874) (lf 3293533) (lf 103358119706632)) (node (lf 15100813469) (lf 131957436039342) (lf 123154966773776) (lf 7248052236)) (node (lf 1405189058262908952) (lf 1007727) (lf 12214337590) (lf 111058459639828)) (node (lf 1687755) (lf 3227941) (lf 100061195862070) (lf 7748524321546269409330)))) (node (node (node (node (lf 13745036271623) (lf 118759604715576) (lf 13745036271623) (lf 13745036271623)) (lf 47834460741651) (lf 3473719) (lf 6375440392)) (node (lf 1286173) (lf 68725718556701) (lf 3375473) (lf 97862709297160)) (node (lf 1425579) (lf 8121147495) (lf 131951596797976) (lf 108857825738764)) (node (lf 9224227823600260169882) (lf 8657969249) (lf 15033172032) (lf 118759604289572))) (node (node (node (lf 1207006483456303114) (lf 108859436531782) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 1531287651155091476) (lf 3342663) (lf 111057050353700)) (node (lf 270351) (lf 15101272225) (lf 3219847) (lf 115456506216456)) (node (lf 1466419) (lf 141303956054201) (lf 117658213859356) (lf 7248609292)) (node (lf 1564847) (lf 3326211) (lf 14630469708) (lf 111056849027108))) (node (node (node (lf 3422724115) (lf 115456506429522) (lf 3422724115) (lf 3422724115)) (lf 136354476007638) (lf 3293523) (lf 1342275592)) (node (lf 2214830105) (lf 68727060930667) (lf 85771570872336) (lf 6174179340)) (node (lf 101717107957927) (lf 68727329366077) (lf 100067235512366) (lf 101161244229652)) (node (lf 14362984647) (lf 3424537) (lf 136354072559706) (lf 972886382303821862))) (node (node (lf 13745439023113) (lf 53332555817045) (lf 3408225) (lf 7784792072)) (node (lf 303139) (lf 1657386792662171752) (lf 1008885487811166224) (lf 91267250044940)) (node (lf 12416639129) (lf 2105591) (lf 123157516910646) (lf 7248609300)) (node (lf 59928551710733) (lf 3162407) (lf 113254932774976) (lf 945853785262669874)))) (node (node (node (node (lf 1188989885118226438) (lf 101162855235640) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 102158438020455122562727954) (lf 3391803) (lf 7785406472)) (node (lf 51131384602653) (lf 778331) (lf 3506545) (lf 101161244229640)) (node (lf 11142112669538808283150) (lf 16712130775) (lf 83567984508952) (lf 945866977925742604)) (node (lf 68723570860061) (lf 17249050865) (lf 622664) (lf 891816085010481188))) (node (node (node (lf 5301985295) (lf 945866980207509578) (lf 5301985295) (lf 5301985295)) (lf 12618104422856248672278) (lf 3260747) (lf 7785406500)) (node (lf 516111) (lf 13060808272824844697634) (lf 3441021) (lf 6980075528)) (node (lf 12550856883) (lf 1153058410315055288) (lf 138548935098396) (lf 108856349065236)) (node (lf 11806492703664705601568) (lf 3293453) (lf 16912449612) (lf 115455969345572))) (node (node (node (lf 1243039678253408274) (lf 14496399464) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 1794139) (lf 3359063) (lf 103358119641096)) (node (lf 2214797329) (lf 1639378441399517260) (lf 100065222246416) (lf 97859890610188)) (node (lf 9076653869361651826838) (lf 114852675792889672121417788) (lf 11677564974) (lf 945864778902454292)) (node (lf 180324806475784) (lf 3391773) (lf 138553498501216) (lf 118758396723238))) (node (node (lf 10330428900450345598984) (lf 51133398294557) (lf 3514795) (lf 111055640756232)) (node (lf 19596091426) (lf 1974511) (lf 9297861658262689251352) (lf 891813885987192844)) (node (lf 2039993) (lf 2056431) (lf 12482773050) (lf 118758396182564)) (node (lf 12322920488879339913230) (lf 3162411) (lf 1080987063388209216) (lf 97863783481394)))) (node (node (node (node (lf 2885787659) (lf 103361341620284) (lf 2885787659) (lf 2885787659)) (lf 1753299) (lf 3440961) (lf 115455096930316)) (node (lf 51131384569869) (lf 1827035) (lf 3309941) (lf 103360267517960)) (node (lf 11745419407) (lf 2039929) (lf 95667980976156) (lf 115455969345548)) (node (lf 16980091037) (lf 3162371) (lf 14630469704) (lf 909835981346619428))) (node (node (node (lf 1224988445433233416) (lf 111057654480970) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 119311441748119) (lf 3440975) (lf 111057050501194)) (node (lf 1319055) (lf 7986798631) (lf 3539327) (lf 7785480200)) (node (lf 1507506) (lf 8389615707) (lf 1134992876326354972) (lf 7248052244)) (node (lf 680003) (lf 3457297) (lf 136353267253326) (lf 14496399396))) (node (node (node (lf 5838675991) (lf 7785480284) (lf 5838675991) (lf 5838675991)) (lf 104576584825608357357895706) (lf 3359067) (lf 7247855624)) (node (lf 6509830161) (lf 7449731119) (lf 9664299024) (lf 115454224138252)) (node (lf 66524816023607) (lf 16980590780) (lf 123156980039726) (lf 108859436351508)) (node (lf 99739700883462732043010058) (lf 3490079) (lf 95662612414510) (lf 91267250585638))) (node (node (lf 118759605141657) (lf 53332555767885) (lf 3260771) (lf 7248052232)) (node (lf 10847144912192639614982) (lf 7986896947) (lf 10201071640) (lf 101162854842380)) (node (lf 94905178124558541550600218) (lf 9445859000902036996286) (lf 131953878499386) (lf 891810587452260388)) (node (lf 16175079631) (lf 3506479) (lf 119852807913544) (lf 7748542339243313807416))))))
set_option maxRecDepth 524288 in
private def p14067 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x912468c3110651233e16985dc91170e2c06d888a814b02240cd80a4919b005445a48cb82020492464c41b037102ce06883c107b202ca44ac0df112a010a463c00701fd231600a8076918701a4121489b80ce090a21fc89b087d230607d82fe917f001c15e8486917b0fec14c48bb879e107c0dc48b987b2108a45bc033008122d602e80768153022c054443d88c210f244bc897008522ce06f82aa91630dbc1ba835c915f076c456c2df03e9046616f811891570e8c1f248a986860d72453c1a510e922960408193014512fe0cc84be914700c402048a1870a0aa2144c1990511227e1c381b706ae2276232841c9137116411c448b8492122a44cc0150085222e155888b00ed225e1e783bc912b21b415548938d2a0ee2448c0cb00f121ae01b81f68513034c144886a911f014c03a488d8386221618a8063047121960328154901b00c40db84bb00811fee24c82f08d3f01940ab40b38166028a25fc387036d0b5e07b888105ad09b6046834704d90bd602980a085df0bd41b182ee897b0e440db44bb8782108a25ac0e1072606dc259c423074e0aaa258c3bf008512b623d82f2894f0b6c0e181f68933109424c43d187a2108a251c2a9093b0e9c24b44818902010a24ac43b0771124e16f811a867f0cfc12e448d90da010a243c3a507a912061e1849888eb0cfc23a447f8066010a15fc0f1057d096e14b825a85ff06a417f447d83461fea23bc0ef101911d614b847488d706ec24341b9834606e208cc1a902310436079810c821703cc085446381ba12c20e5c1bb0395052e0d3814a81ff03c407f40fd81e203f208dc1a90235045e0d4811683c306f40f0414d834e053209ac0f50269109e0d18864836b068c0da41b3834606ca0d8c1a3036108560df8214839306ec0e441cd83760732109c1bf042508660df821884bf0a5c12f41f5853607d21d7c427075d109621384248823109c2084401884e10021e9c42707a50f0e21383c2817311dc05c43d988ee0f62221c4770885106623b8462878311dc1e043d188ee0f42002c41900090fb620c83ec880f106420343a588d60e92233c46b08cd0ede23583b6889f11ac227447b892a124a220c49508810ff624a83fc88ab129c22a4459894e1162232c4b50965118625a846088a712d42294417896a105a1d4c4bb0751117e25d845e88af12ec22b443b897610ea20ac4bb0829102625d8408888f123424e4435891a1192209c48d0825021e251808687f7128c21a43db895a0f6a0d2c4ad03490f86256844686d712fc1b543df897a0daa15bc47f056d0f7623e82b687b711ec15b43d589020ada05cc3df01710ebe1f080b8875b0f7405c43a987b602e2043c3d5010d00161d78004874b0eb4002439f8752001214cc3a5000906961cf800482fb06940be417f834a05fa12ec29704b908ce14c8232846f0a6411b4235853208d211cc299047107de14d81f683bf06f40ef41e3837a078a10bc1bf042d0aa614a82a8854f0a5415342a181c2221214fc1ab0d3d06be0d583fa815b0e4c0564125835e04920fec2a303f9099e14f826682a706b40a94157835a055a0acc1ad02b1063e0d5818e831306ac0c441878356061a122c2a10489090e150824282a306b40a84155835a0552158c29d056109ae14f826a84d30a7c134426d853e09b243bc1ad10ed222e23883cf894e0f3a444c28111051036253840c910f0f2c24f4885852a0e4c15444af87260a0c0298667095e034c0c980810141220e070886a8d3f0d140c442ab852a0aaa252c4a70949199e14a80d505060aa232bc6570cce027404f864e8ccf19ac04c865a8caf199c32b809b0d3d21e61b7837506b121ae14a839305520ecc0db425b8106083412d418b8356062a05dc0bb018601e2247c48301c621aa099c0f50265120e071807887f70d140c543b588d60ed21d8c48f07f50bfe018811a857f0afc17f8147056e03fc1d88482831b06ac0c6407d8176030c03e480d80a2089c07c887100ad0f2e23583ca879b10641e646af901a08a411286ae901b1aac11386ba90030b740d4803102311fee1c381b48f1f0d3c16b4403859a03cc00f80f702160fdc1f1407f895a100a03dc07b017a01fa0a4c1a7029102b60d180ac8d2b12ec1fd44af88de0f5e25a83d68917019c03e40b38166010223ac08304bd0ece21183a788ee11d2056c0e1037102ae05580bb0159005e00b83a187ca0d8625783b2867320343c7880f01ee0f9c1d3848b074220044088339069a202a19cc36110150cd619c836f06690e861d081bb0ff610a60fc81e687431a543c781e701ee0f8c1d0842910f207e40ea87fa910321f41f3487f869a08a4183487d8946122a43dc34f060d21e60f981f90ff60aec00481c890ef0c6c034815490eb0f8c07b4433886612b41f14873844e014402c487187d20f2624683c889530cac1fac3d108ee12a21b0c2cb03d60b5a1afc35f06da0d820b5c06502d601e21d8c3b107e910b6235842c891f12ec247486f895a10ca226c3a108510fde25683f687570eac2264487857607221d1c3a3090d10ae1d1842a89130b5c21984ad09110fc625783f087df12b41f7486d88e60efe24a83be896300c402140b7816e02cc1a0817f06ae105425d84b0836f068c0db486b818602a207bc0ef01ed21a61b9836d0112062a433c16f00ca01ea432c0e10369) (q (ReplayFast.packedGroup 6 0x607b83e710fa0f8c07781bf05f6000401a8057859607bc1ed82d5058617e201ac5ab03e21d8a000c2fb01ee0fa422383eb08ce0f8c1f0844d03d2079c12b81f3042e084c000823103a611ac3ac8035054a1d6c1a681f1052500d6127831f060900a601082cb0f49004e12b8212801719b4331866f05f603dc1f48447060e0d34335400580a2001417d800b002619fc328802907c2126c33f82fb10fe19ea014c1bf042a085c118825703a607a433a86770576008416581ef0bf2131c0e3848680271ec400982fb00a2085c12b81e90d4e096435c401385f611dc07b83e9088e21fc358400b85f601440df8013078e002c07780f707c60fac1f483e107960edc2238215042e21cc02b83050462095c04d806d063e094c0f48853002220e2005c2fb00a206fc005806f01ea00d41e5844f10e6026c1e481d5001217e401483a480df01bc224844b08560fec04a81ef0f02079c0fc81f30efe027615d81d50012072204ac5f903aa1dfc0e8842903e61e0401082cb03c101be10a82170462095c0e981e90efe02743c04035893e0bec182831f006a0f141f08360806b127c17d830506420c9418f800b060e0d2c43f840700a206fc4398057012201b4037809507561e1420280f5026600d409a4095842a085c1e4823104ae070412981e9064500d60bd83f3006a0af400380fd056e045416681130ef900d61fc814b0816103c20b83fd02fe0b3400f82b702160e7c15c80350235002e17d8051037e18d43198789085a04cc09a84a1093e0c1c182838106820c7c190836108a20f34439805701320254048809b00de0d5c25b84b9081a02e405b800b064a052a250c3cb10e6026c3e1442d85f6101403f844f09360c1418f8360880f21ec04c849f079621ca1e4c2150462074c3d143c790620bec02883c70936127c1f083cb042a21cc02b82310132166c03981d303aa1e2c09d8796878f20c417d8305063e0c941b08451079a21cc04c809b0f3604ec3c8436185f6014410a82170462095c0e981e90646094c0368057078e0d841e4842d0f4d0f2643f83c907db07543d143c98bf200640f7879e86471efc3d687a1013b07bc0ea85f880270bec0288013013a03dc1f183eb07d20f841e58447042a085c4398057060e0c14118806d04fa0c7c1298722813b1b9c04e82fb09420c1443d83250db604ec36c409d80a20f34439805700e61b6409d86db013a1b8a038c2bd118d004e17d80510026015c1e283c707920f841b083e9042a03dc11881d3085a1b72009c2fb00261c9c37080f707d2111c43f8722802701c4039806f00da0bec028801303aa0c8c10a82170462095c0e981e90e120964387432388a20f841f6849b01ee0c1c3738301869a1b8a009c2fb00a204fc0a0817702d2064412986010bda179c1188323064206d410a841f084611441f0840d07b20f3420383ed09360524439813501ee0c1c452834d0dcd001602880050dd2198400986f50602240c07b806d07c60f9439483e10746085411881d304a61c5418f81c585760754164401380a21ba447e86ff01ee0fac1e5805902761c1c04e872c800b01440df80050f9603bc0e286c0800b0144002868101ee0fac1e5805901361aea008c02103de069401680110bf10016418800503e21f12002c051037e17e426381d50f5207440fc81f30f66008416581e108720f34002801300ad20c602881bf01de07160e280f68f4b07bc0f0446b83aa11aa0e2c3eb0796015c0e280130b35071647f85aa81f3244407c87c90e62014407b83eb0796016404d885e81f30bec0e288570f7a03bc07c83e9088e21fc42841c5838a1f1c35e872f0f620bec0288215042e08c412b81d303d220c4421800900421e920e2c2fb00a2071437287b1042e095c0f4871904b21caa3d8c8fb08a11e9607782fb00a206fc0d28005078a126c2288057060a08540368914838b11dc33e82fb00a2071410a83e1093621fc3e041c588ee0bec02881bf0462074c3d28009122e17e426381c51226085c12b81e90f6200841658486922711441f083cd0936015c182806d1225245e0f887c088ef0bec02880ef08ee03e403683e307d20f842238215060a24561188913863e094a488c76f0ee21cf417d80f707d2111c183834d0ed5091618d82448913008416581ef09120782255c38d036a12ac19448e991d20162255c4250955243e1c68329095610940dc4581871a06e2011c1990b01002e07880230016001243dc22705f621ea486c8fb0941242e12c81e29103220416a442d83aa0062163c2bb058d0f5621683d4921305840b18566920f10341d649058882116a468c05f11a20fd61fa80748033002400c42d185a20f6a28ec51d119324142f4440988122322482c15d02c217d2481c04f11d524060f9803d05d2081a47fc3e307d606941e5802900b123f603988ea91f70fb407b48f980420fac1db802e91ef065c2bb48f5864a164a479c59302ba15ca478c01f005d23be04d805891db075415d8009039523ae02b88e990e203da473c2dd05e12396204841a86d710941b548ad806e22b2471c03308b6115c220846d03ee0d8c45943a180320e8407b48e1811a0d1c13548df873a237225dc4bb037105f6040834102f9237607382b091b70e4c45948d9862a018c0a548d780be0c4411b48d5825e0502469c16100ba0c4c0a5424580d2) (ReplayFast.packedGroup 6 0x754415449d87121272220c319088105260b081488bef0b7c43541578636055a1e8c07707a206c2251c38911a10bc61c784a305e112fe25f851a853f04dc14f407580a601d2263c4c70b1d12f625f84bc816f036405b44bf893212fa2f6c4f30b2117ae00380090ee9053e0a1814f0281179e17e830689730bec18341238246043a24dc49b0b0511de25c84768af310f427f449b8a4e064c2bc407d849e01f2161c43d0586144223bc49b08ed13ce27985328afb0f34162810a8a7b0b14179430d861a140228dc391037114560af81630a2912ce25980ac898f131c29844f5893212f2279c1930afd131e0c9857c897f0e4417844b98936036406984f483f70dec0fd44b78e5207bc41e44ad801a03fa17ac28f05e912a6148827b051a182a253c0e10555119e09b8467031507ee0fd830e89431c340ea8724893f095419c449d87160e342fb449b81c2035406d84f2891703b415844878f4219e40ea87bc88fb209c42881d50d6111de28c80cf0a790f1618881c3078a08e21e3c49d078d11ae0ba8210812304dc0488467818605521d6c161075911860b183d8875b0e04067805306060eb2228c0cf111d095e12b8443084506d6018855880eb033c03a81b487eb161c2c281db0b190f6602980d903320a3c23e8075883e108c1e783d900e90eb602e831307e90d861b083ac8143091c1024075814201d2227c5330332176a225c38106060ca2224c15d0ae91106080817102ad10fe2c1815d0ad110f648488f284cf057c13343fb80660fea153c385054d10ce04580a6885b0c0c1aa42a7850a0a9a215c43d04ad109e01b83fb80c60fea105c16304150fee0e1831507f510660cc8530882f05dc15c441382d210121fac3f50651103e1c582aa881700ac293440784ae167a202c13710ed100e031823684bf0b1412f43fb887e07da1e9c05d03860c5411c845b08ba11041e984a7015e01da1f9c05f07e50fe609b809082b304dc04880c302b1052602e814887e7070c1888238879b0e3c15543c980ba01d21e3c38f054d0f1605a81f68767154c0b184f8802f03dc0ea8009002d055e0348156866f091c19b43ab8e5e197c0ea871280af0b0402b43a581a6066423e439f88c210720f1c43303c5028605880a086c310340a443578a3617ac0b185fc864f02340c742ed862612a412d4299871a03641764087810e0a62191c38b0643036c155430f8492226a186c5a5060b058c2c142ed91a623940da42d58b8a058c2c442c382be13ea15cc37106f60cc212fc38904bd082e06c820a856f070c11c420b872612cc10542a38202055a14ec10100dd099e189832a84bf0c4c176832b026b1294248402f85fa013c09a400380b2000c0174133809e04ca0b3c22702cd096e06b88cc84b3037440641e181aa078212bc037115d086606e88a2842b09dc12d406f80ca01ba0bec19702f9084e06984be8153039c054421181d6122a105c393084d081618d88c282930c4c0a44203854600e406641f981b201d20f0c2710551077e01982db03ed07761b8837706b104ce17e8132838f0bec18241bf90de00a20d7c0e1072606e41d982a0831b110c0fa417f806622520b3c2fb029621ca0b2c2050256080a0a5c887060d046601b8118828b051409582a3053a08120a2c29d0546080a07ec0fd0371042e24e82f281fb12b421040f9913a0d5205cc39911b902de188805f071a058c0dc841f079e11642528077047207541954095868e02340c64091833a06ba037c16f02ad015e00680fc80ab00840f6890a806b0d0c13340058416000400286af002700140098227044a1cb2016c17704a9004e0028225044e1f140028013044e08944304013800a08941138013006a03dc1f3887d07d60edc1f1886f1082002e16581ef0052002c016403581ee0f8c22681e703e602741138225085220ba009c8630f921cc400986be805b00840f7802c802703dc1f183e107de03bc02881bf00261f7c00381a5003e00843f2884503d2095c087811501fa0acc1608219106608c40e9401381ee0fa420983eb07960f8c1f080ef00a206fc0098103028a041440b807302ca01540b380d3071a026404881b7083e108c2528419064e0d94188830d061e08641ed82cb04bd004e08a811d08061f92002c0050ee2088c3b54005800a19bc111866a800b001400980350e821d9c0f380f703e60f8c226809d03f21d7a01ac03500ae088c3b1405783ce03dc1f1844d03e6027411181f90eb5004e009877304461db2009c0130e8200d6111873a802707bc165802101ee0f8c1f583e710de0edc43e8029005a002e48082d4800b1b5411186ce800306fc07c80050016000436986c30daa03bc17d80f707c611341f080130d960b2c1ed82bb0d92074c118821304b21b3a009c1e903ce095c0f98213013a08c40e986c880230af400380fc800306fc00087730e7e0bec07780110eba07542fc8875057611341ed809d03ba07cc0f3876480230bec0e881d303e608c407b801107c61d941f0801303d1004601080f707c621bc00881ed0ed900460ef82590ed90006000874105f6004439b81d103a610a40f982310e7200a421b83ab0426096439d401183aa17e40f8873a800303dc1f1844d000200443b381e703f207cc04e875e802303dc1f3887d07d60edc1f1886f01de06fc01082cb03de004402b821103c5))) (q (ReplayFast.packedGroup 6 0x622414c5c10b0e06542bd482789ce00ac298423790da08da40ec2670a4120662b685c502be1622193c10f064d004e0098596866f0c5c19b480d8ff61492246c1630b69051611e8144854f035c00a8031091a0a9a224c5950892144a3fdc4f102ba14823fac5950966175a0dac47f036a010a21fc43f0a011fce26d84b309cd1fbe26d84eb02c61322383c1910e0d1f9e292802b09b50b5616a85068c1b1f9c0a14125802a0cf201dc2e500760492064c0c90199127628d81b9093a18323efc7c9069a1f021a9c3530f890326064822086cf0d9c44f47bb8f42160a2f2c1430bca04fa3d6c7ad09fd1b0e2da85030b0a1e442d8466781b21b0a194c38d0651065e1c5866681e7069c0cb402581e60092025c1a700951e663ef8592808b04fc0228142896f12dc42d469d903a1e6434e80171031152642887bb104e005c358428384fe0a0414185488fdb16942c1815f0ad113f628685d502c6163a1fbc5730b4a158c2df83f70b910e5e27e84fe86bb0e5c1ae44198832163a3f4c5a10966160a3f3c13f033a04e23d2c7a509fd1f7e29a81990bb9008e0c980228f6312cc2ea47ad8966143227ec513032a13f220cc4190bad172e29781990b951e9e1c683870bb91e96289819909e11e862d381990a4d1c361c681b28e0f16c425a85848c67160c2f4c4b50b4102960a080a502710f4602e83d08a3b04dc3194517834204ec19341cf8e0e073a28ac6b310ae1efc00b8828865b147419685150a2d0cb619688c8831f063c0d0432b87120caa2f2c1370341063e09d818e89970cc418c8102864f0d1c193416d82da0cc2250c31902da1ce2216c4a10cb10cbe06d84ca865b10b40b085e4863b0c741bf406b848201aa0a5c32d065e0dfa02cc14b00b1097612e83750e7109761ca835a84670dd41b68330816311c4236845908be08cc11a83650162097227dc4fb09f2140428283f70a11000e04d83eb07960edc00144cd859613320f1c2cb03c509960ca852281930994064442d82ba058c2f440bf817e2242199c3990561092e18b824b066509862d1859705a6169a0a2c14504c10f6e0a2870c86ff05141bf4381870210b2160c2c107b51e3e1f283a3058d0c1e0b08018856b03dc1f483e7088e21f418382b50f1d0a1614281ae88070c5420142f3871e0bca215c2d3097d020e13e80828147034414880a287ab064425a41878856061a1cfc02b01650cfe10f88e080ef02d403b408381060cfc1cf83a483930f540e4479f81de229a178c28505e1120606b8015090214f21e8c0d907a103360a280cc8193031c064476d81ba06e2253c3870ed9061e13c818688df0e24237415582da0552213c393094d03860708426853f067414f42f5819e0bd23cbc16104b50a660ae829884cf0e34133479182c612ca3c0c3230ed611c23bec39911510d8603383608eeb037428d476d832a0ec222bc28711050ade1c684ba83ef070c21d845703ee0da415b433d867a236a3b5c40d11aa052207cc38701f206ca3b2c84b0e3607bc41a40d581aa034c06884ee81fb0e4407e4763912e1b023aec3910d951a3e18a868e8eb707cc103475987360cc239cc39506610f76231889305fd0cf6436846286770cf419d83dc8e4b057c25d43298626057c194410d87120b1408646a781b2146a03ac38d02c601d2347c20d080511d61c384ba8317070c2fb418783b611d2064c0c906fd054e18c8152811302240c34151826e054c0a88375031512b616084ac8083037c02040a38056028a09ec137027910be07586a6881f070c471888c82ab04dc0aa42f185a60bc2205c16d080909861bf8261044108de06f840e83eb0c4402f82db006607d448282368027102c26e40018d1e07bc0f88013085e000439287ec80271a3c0f8842f0d1e07bc0098725885200140f387ef03e61c92009c0130fd910be10f87f304761fd410f82310f0a1fa421788ec8e4b1e0c3f38715885e0272364c44d01391a3e0f8868e8d7f0c643644675850606ba237c3110ce9065e02e89070291028e0408197014502be0ae88b4808b060c09c403f807e02bc02244538712107c21084a508f61afc195418b8186062a117c2a9045e114c237410b85ba0e3c08580868e270884122457981b222ea161c2c30af1182e46785d882ab0c640aa44cd910203da25cc15d0a1d109e06c80dd09990fde16f842685f703cc00f81a485db243425c421780a2089c17d8216852703dc45581c4821b05841764085852e0a541a68292804b0fdc012810d010a0692217c8fb085d0d8612586ae809b00dc305404b809a012c02783608e1b06b418c837e8e13067c1af4707862e0cc20b3c09b02cd124e01b849289670e4c25946f581d60e6412482b08dc30e4425946d3837202d420f83cf0d811b2e06e815d1176096a25dc0dd09751b260b9869e897712ec02146c380be0c441c681b9083e0f3c22c84a503f2235c11383288d83035c4624087871e22ca00ec01d010d1afe1b482f2815b058c05640e581ca029a357c31704851a9e1ce824d05610496088812480f3041403c43b181ba06da08dc2dd02360ec429ec3890a79182e16f88ad0c16046a1e2c2db07120b141798491092e11641e2467f8976010233bc06500f10f1622183c48ceb0b14195457d871215f2319c16f10c912ce07084b28c17110c1ff460187221fec0d945fd90b2) (q (ReplayFast.packedGroup 6 0x99205ec06d1019025e0bb839d00da149404b87fb06320cc204bc0cb099e149c29280d902ee02f428f812b0a660b741ce80870a5e017c353841f08b203f40ea80970661032e0bb80bd0a3e00c406b80870a5e017c29380150ec60e74036802504660f6c40640bd8a4a01b401280bd02b6058c3fd853502020c640a980cb026e044205ec0870a5e149c09384cf0a4a017c36083cf083e1dd4050c1290a65021e293806f0a6a091c0bf84cf0a5202f429982010a5603b4036852501b2021c3fd81d10141021e04383330a6d05fe00a80bd0a6601b4292839102fe147c16e803107ba12ec07d815b02ae1fea0bfc06f0a6a149422080bd0a660e443658520817b01bc29a8247073a04ac26780d70a4e00540ff852b056202f435781c108fe0ee421d817e80df01bc293417f8bee04a428f408785b610aa037c08700de133a043c12b0a660b1429281630a9501be292806181ae00541c681630da612ea012c2d90a4e009429a80870a6604ac17082e3099e14ac28f803300c213c400a80d708fe0ef41dc83cf08b21a543cb83f305fe148429780fb02ae056c15b852480c3021c29982e30a3e0b84295812b099e149c16c837b00de14c4235852f03160fec222852108020182037c0870a660b8c28f82e10a5604ac26780250a6a149c16c837b071622cc0bf847108da129434a843b05fe17dc07d81d50a4a01bc40e4087804a14d429382d906f614f424b83a70886095c267826d09e206941e281df0a5e070418780870a6109b612b84cf004a14d416c85270a7a125c1e0801501ae120423f803104e5095e01285350a4e0b1416c80e909e2149406c816301f900960128531085e095a132c2010a5507de019847f03ee0ee212bc37b06e20cc427882f70a66149c1be8171006a1484292875d099d08de141852c804b0a9401284f106e20dec0bc833083f70d8429741a984ae1db200fc01f11cd00960128530834b14ac172851f006213c40d481a50a61010611b804083530b9428f82e10a660b641bd81fb0a4e14bc29e82c50236124407d84a508de056c34f852104ce14920d2c52b05c214cc16c80df0afa149a030c8c100dd009603682a506ee0dec13685350a4a02e4259819102b61fec12e846704ca14da00fc0db052a06a401882ff100201040218007057a0b3400f8015059212141f781a5004a231c03083ae84e7147c172852a84db1e4429242698b220986074812b097215c212fc1a70346178a105c0050d5504d600a87ac81e704342ba40e58cb61cac0ea870e812f0c2c11c409387020d942254035806a025c0bb815b02d2024a05cc531096a149204bc035024e05dc0c8815b02d204d201ac035010708040e8403582ee00d4093815b02d2020c049c0e90256150c12187ad0f02024c06c858e8127090c3c0876b0b1e107c24e40838092011c0418201028204bc095803d0d3a145405c823d069e00f434e80e901560d7c2a485370f321e942ba85650b82024c04b8037053603ca05cc35b01720982041c201028204ac15680ab06be1a8409c80e5000a0b9c0f380c904da12a43b2808281cb03a409583f709f6162c13480b70b9500d60b4812702ee056c01a80e4826b0a8c2a1820b0bfa0b7412182c50a7a0c4c09a42438f62164a072c19101d21b0c1518543041617f416e80e505a61fd40cf8477065e0b142be80fd0b1d039612f86010b2500d6100803506de0db41cc82ad02b609cc12180c3021e039201ac035091509ce0c880e902560fdc27d82690b0616742b7859a84d3162c38680b708a6171a01ac2010092011c087815b025600f43cd800505ce079c0648735006a09a40cf827b04ea1b3c13c82c50b8a09cc2e742798a660a342e142758a5216ac13b85ae84d303a409582790a3a09d42b185930a22176430584be806b09a401a42758a3a1b3c16285db0b9a09d42e1451d8b5616bc13a85b68953020c28e84a90a591e6e07482528b1716442c383c50b150396072818e853316942b48583053214021f6c3ed0f81113e22785908d2323dc2ca46538ca60004348420b81d204ac28785d30bb2082c2c8473590461aac42480170f691a86095803d04c21eec350879c86b7126c3dd834507320d6a367c8490e3a07c4426428385061b3a350c6a1103e005c40d46cf8bae0a3c29846678cee040a2bdc5870a56064c2bd45ff82be161a2fec7ed0fd103a60ba812701d219dc11f45198966149228bc1f103da20ea229c2c508a500d601a8516865f164c29a85b508ae175213cc5970b3e09e42d340e181c20cba277c0e10a32035c27740838b6e14a42c280830b5d1466070832f0a3117ee1c282aa8bf31dac20f432f81be0cba271c031006e13821d6c4e3099e135c27684eb075a1322013c05d0299003e013800f0f3d0ad61a782b48adf058c3334337873a0cda18ec1ab063907260dd81c882db0c640b643d182ba0f422a2c6cf0e5a089c38d42a38aa612cc2af40cb8546032c46545438ace12cc2b74541820204b2195c10102ad08fe0818106847b17f435a40c9847e08f4064427b84f615042fc82770bf509ee19585ff04f6150a195c273051a151209ac13506551b6e018801508e9128e06b84a281f3065407c454b88a61a9a28ec28b051a09cc2a544998932146a25fc0d905ba12fa134c08b04d1126624c82ee86eb1e6c39a809b0db5062609b851d06ea) (ReplayFast.packedGroup 6 0x1d4407e8664807b1d4c39986c70e9e00943a684290e9603dc1f1844d0ea2199400b809d007a1d6a13ec5bf0a0a058c2c3427b81ba035c27f41f780be035c00a81f684e7042408b41c78446071a137c3c705e509b62e984b50b21052e1ed814b047d099e1c6826684d3203c40581f10df5085e09f8139833604e2101c0f707d60f2c1f183e105da085c13e887280930124101411f81d204b2014c029023d012e014804a844b00a41ef41e980c2163a0b7c12902dd03fe2d384ed002a144a053c07300a20894475408b904e16c2042c08b01ce029a014c29b052e09a401486190c36188c30780f707c611341f0809d0c3a074c10b861f04761882014c26904de09cc014808504f609cc1378269052a0d340f881e90c0e069c30240858c5e18fc13688fb08d100a6139826904de07bc14d8029086e10d404280ff0c6109ce139826f04f70a6c31880f707c6113443780290c7e10a431c8647013a184a139c269045209bc134834d053609ec314842904e509ee14d86270c5a1c543084273891218aa137c6450c6a0a6c00286490c2a190c10f80f704760f8c364863a84db07c404242698c9a18dc312864b0c2e0a6c07b83e3089a21bc04e80290c7a10a432040ff8536038e07f8028817705d407180bb014d099e06e867e84cb15b40ae850682430484096410190f2040212bc6e901361f12086c59309fe164408685668193007406980d109b5030606080c8828b03040a2414b8182052a101c0c1040508e6060837e819b030406642378a220b1428741f981ae22620b9c1790e7101e60718078815f0c6435f817301d21d642a0409581b202ba011c0950efa02a400e80230d21033e06783c882d703ac0b54035818200d20d6c0f707d2111c1928229069a0c220d5c021059622fa063c57903f103061b9837906b2030406380a7035606b409c81a10281083e039809b00b5082e19281c483f708ec12941f58e061ca41a7872683c7034c2c041df83760b020ebc1cd03e2072c214882c839b1b9436881cb08521c4432e8009000a1cc438e81e7043e1cac0f9823101ee0f8c1f4844d088e0734159887e8397072c0f781eb0e55072e38c81f1107d069e1cc81a681c313bc15280e0828b051410f41a786860d6205ac0b5111506961c483830c0505462a28151001608943904151844608a43664135826a1fca005c00b0cdd00960f7802101ee078c16581ef004a09f416b40ff91f610e2005c7730ee2002c07f875480171dc436a874101ee0f8c1f583e710de0edc43e800b0ebe05440ea8305052503fe08287410daa1d1c07f80f707ce21f41f583b707c621bc3b9800b8852002c3b340ff857a001c07b83e307de03fc1f583b5089a1d7c0a881d5052603f40e58017060e128a0d1c8210d520754423417f841621240ea882282e31c6c11d872282df0e6c2654153825609a20a8c66f01961d7a08ec11d020d02c6106826f01620a8208fc3910346057c189836b0ee9042e07d8156820305dc39c4019838a0b1c04e88ed03ea006207ec0f703aa1e3a065c1d500120e8205ec87100b502e6096811f020d025e0e8824480df01842c2402591f203da00fc0e9049a082200ec0970a4e007405c81d6803b01bc299801d0a62007c27880250a6a07fc29585270382070c0fd4025803e13c407484cf004a14ac019801d0a62149c04b80bd0172075c0e1852f049208142928521071a1c9205cc4310786007c27880e9099e00942958033012e02e205ec01f09e2149c07484cf004a14ac01980970382075c21883c30173149406e8042804b01bc012853280df007c278801d0a6203ac0b5806e8143114c3ba406f803a14c400f84f100de1484292801f09e203a4267815f0eea114c2934097803e13c400e853100de025c05c8521003a14c400f84f101d6028433b40b98a5e0c4400f84f101d2133c2938525071a03740af80630372107c22c84a50472075413340a1803e05d42784097803e13c400e846b0a6101be2178534804b00740ff8530803b007c27880e9099e037c14a84c309820094299806f0a6e0e142fd847108da11cc23c8459077e109404b85210142147c018852508c61db410c84a702b6057c29a839b0a5a0074125852e803b069c0318403110a1a3c1d4820f00120072050c0250141025e292801f09e203a426780df00de14dc2fd8479084a11b434a80250a660a940b780970252147c01884a70a4606240a8810901f6045a04bc191017101be15280b903220d7a012c01f09e203a417482a50411007e012853101b6025c29b8385017a14cc07e84cf00de14d40858171079a007c23c8101084a14941d884a70322032a085c0250a62025c03685250ff608dc0d7401f804a14c406d80bd0a6603f426783cd08e611ec1df846d0d2a11e403780970a6e0e1426184c10a3e0b7400f810a81fb02f429980970a6e009429880db0a520bc416e81270a3d032e0a88522817b0094298851900de14d41cd806d0a4a05b43fd40b588e602d4258405985fa013c02c4097812e00942988525084e11e42128393099e01bc29a876d0172056c0c8825c812f0094298812b0a660e3c1908479084a01b429280970a6a1b8425087fa812f149401280ad0a61021e02f86c0804b021c29780250a6a14b42b78524804b032c2678527025614cc1ce80870a5e00940bb809704660f6c29080bd07a6)))) (q (q (ReplayFast.packedGroup 6 0x73c06080050f1a201440180190d2502a628b847c814f058c2f985f1078a17ba049c70d083e1294194403d8112007200cc03d003203dc19283eb07d20f941e584470746071c10587570e1608a41074019804a08a407b820301260f8c1f583e50ff2076422683b50746075400c8016807b00f400580a700e6032c4124093804a038c10181ed0ffd024635e81f10d6d0206132858880eb15ac2ff85be80bf058c304405380be023c02e84e9044601d428785c300a6168c00a864e80bb170c048805f00ea143c029817700ba054c012405d8122049c02e84a10bb501762c885b300be170c14680750a1e014c02e85c70426085c20f841b0102115420a857f045a030c05b40918b8601d4287805d0b8e17642b7859080bf164400e85b30e12176c0498075003a017c38485db012217640ad850f02ba15c4043857f032a0c6444185d3073a0cc2043c19b026e21a40b6405f80ea143c06c801d0b6601742e380ad0bb60e1c043805f0372174c20f84550b860a2c058857f033602a42e6820d045502c61a080f8815b1c2400e405f870e021c02f85d2810f0a142d9405f80ea143c06c81b9083e11641e7805d0b8e017c2e180c70b46089c043823509d2070c10085bc812301742e380750122143a049c28b0b8502462c8856f0b8501d603a80bb003901d603a80910bb6023c2d9827901d213a411185c3085e1764181872c8123017404780e909d2088c2d98279034e170c2e385cd041a087438d40758b8601742e385d3011e164413680910ce9019e148839e80bb170c03385d300ba143c03a842f0bb101d62c8809300ba143c05d801d0bb6084c20d8415018a02b40ad815f00e902b602e850f0b2206fc04980bb003a176c109841d08ca03a427480d1051e113c181835506ca243a049c05d0dea143a033c09300ba143c033811f0b220a740b985710bb2057c2594093854a019c458819104d9019e2ed80670502170a033c5db00ce00741c2805d0a1e03a427480df055611e421282130b21019e033815b035e1642033c05d0a1e019c241405d80ba024c2e980ad0b22033c38482610bb601a4058857f032a22242e140cf8966174a056c0930ba602b42598590815b024c27485d30b46036c02e815b0e12176c1c285fb08e60efc0fc859100621b2c2b8832b0ac1024e2c880d900ba1c242ed85c3012606542bf80ad0bb2058c181890f0626104c2b840ad80ba091c46f409380ba1c242ed838701b206dc20f841d094a119405680cf0126237c2ec40cf815a017438485db070e03640db841d08ca107c25282470bb2024e0b18092815b017438485db051616ca02ec01d00ba176c2c880ad0ae205741ec85c2815b02b42ec805d0bb600742c882130836105420580c4815b01742ed801d0b2211842e1405d803a01742c8817f0ba6170c33a84af02b605742bf8075880a15c202ec5c30bb20074029805d0ae2058406783cf083e078c2c8405d815a174c1cc85d900ba0074091859100ea09dc0aa85cc80eb13cc03a4123868a056414f81230471055605685d3073201741a181dd047102b62ec801d0b86065c23c8425015a1642067c161019d017600e831b062e15c42ec805d02c216440f1841f079e11442e140c5803a176c2bf81a111aa05f2061c12f026e05f42bf40b7841a0c9c2e640918bda024422740b182c60312048c591003a0a942d180b10186024428780b7018b05742ec81550ae102c61fc8153041102462c883930b46031404685cd04e207840d7847108da056c22c845f047a171c2e180b1042a1a3c0e081d90ae202441bd81c303fa16f211ec15b080a15c40af85d9072a092a111c1710b65087e25b8429047906ae15d82bd0fa1059e1a6816681eb06f407a804f0355080e111820283bf03c40ef40c18182087a0c2c1a1030a04fa13ac17109d507360e6872e84d70b4c14583670979085e109819911720bd20bfc177066d02fe02280bf02fe085c19c832d040a0a5210bc0bf042e011412a40bf80f601140bf82170252093c08380bf0206091417b82f902ca05140fe42178252085c083826b02fe011412981030e26069c04285e484d703ac333421780f6011410b83570671085e0bf8045000a068c19c821f040a0cb20bfc17f008a07440ff86c282ff000c03d4045808a1c1c0a14045866a091c10f839d06620c6411980050006165c0bf8143008a085c1358274852b16d42d685ab0b0a15bc28140f389da144c2d385db01e6177211dc1bd035507ae2c8812b09b506fe1c683890b2106b60558657003905c6015801c82a30ecc2b140e38dfa1be437f82030db1000e071800302a2001442786ad0f6e1c7c3b48229013603dc47483eb009e0f2c3f8820f100e007409d80aa82a3038c00180051095038e11d81d2800700140e881f303a608ec0df80030dbe10a43d587b5069a1222001c00503a207cc0e9823b037e10a40f5815101c61d8441a80f70452000a0a8c1eb0e3a05c40a881ac837f1ee439080f708520f8c0df8836852703c445f41ad8dbe1c84366834d035a03dc37c82b507d21c0422385e702761bca0f5c29303d607c4214871685271c6c0f7842910690a0e21487ae84630a342ad409d830a0682021c03100861254456403d8d36205c3ca8811000a03dc404821f07c608c411d844d11da1ff2012c6c70e661d3c3a980250e9a10a43a5803d05d2) (q (ReplayFast.packedGroup 6 0xb6080877d0b6a076c2e7402b8b0a030409485530026161c01580e3017609ec27f8015008607bc0f686b88057004c0b280c10252154c2c3802b0176039c13d84ff002a010c21983f4805700ac2ca8013018204a42a98587000a032400e88b7030e0ee41dd858d0d2a10ec1eb8493023217dc05180fb021207542bb8107035a0d1c046818e8057004c0b280c10252154c2c38709019205c445b83b9087622b40d383f4802704a40ff802d002600ac2ca85530182163c08080310b26010438480e2805700b40ff803f0bae00ac056403f807e00ac016801d0e12034201fc3d50056007401681290e121594259815b067a123c07f402b802600b40ff812901aa00fc1c9828708ae0aa40c8819308e60efc02f802b0432159402d855080bf034402d80b4807f07fc067802d03fe175c0ff8101007e0e342ea403f83fe023c01f8191098e016e1a2835c807f07fc047808b01aa004c09481b704b2108c11880b2802704a40ff8013007e05d405f403f82461612016c01303fe04a40168585024605d405f802d805a00fc0c880bb002607fc09480e100b6154c060858f054e13fa02dc387096a06dc067855f0a1a108c01883c103f100b600981ff003a00b414880e500061c8a01fc1ff000a0ba4055801d052200b401f800303e900fe00e83490e1e1c1437180fd033200fc20c402d803a022c14480e2800b021402d800501c60732002c02d010a016c09481cb01920074002815b00be02440e68445005610940f181b1074a047c0c88120812307fc0ec81cd005602c445680a880bf0ba403280050033056c0ba81770031016e002805b00be161409482e90222019202fc1ff010a00742c280d30252001401682e900ca01a42ab85a900be19f42668042810b04a400282e900ca056c0ba80850b0a140c38480690b6e1b6c2ab4085805a072c002817505d201940ad81cd012203e40ff808503c900b61748065000a1f1c35e885700060eac431802d0edd017e00a805b82ea140a016c85d01ee0fac1e58203013608a4426805b00da00541108097010a00b2002c005039a02fa002c0050d7a02fc092885d0f8e218c02f876e800b02fc0e581f1000a214417c82f70289001605f81cb020e10a4174806503ce04a40ff82f90206091400284cb049e068a092c81503e2204a091c5030223155c2d8812500d1024e0808092804b1a64339865501ee0fac1db81110d0e009434b81f1024504460d68111027d048e04d88f082230604088412181a205dc12e40c385d2030a086c10d0181008e0c880228127047c2da405d82be024a00cc01900b9047e00c827481e7006407940ff803203fa064c0190191046e00c812081170064045410b8032150207cc019026902e600c80b881c3006407040ed80320eb2074c01909c5038e00c87e681bf00643f740d58032035206dc0190259034600c84ec819f006427340c780321322060c01909b502f600c84ea816f006426b40b580321362058c01909a902a600c84e0814f006426e409780321342041c01909c901f600c84d280d3006426f40678032081a032c01300a5017607082430fe61eb409a81e9016a0c8a023c065090500d618180348027004c1a480470b0601a409584dd0b4a03742c0842300ba02ec3d0801d00ce165a02ec0470b4a160c034812b09ba03742c08423074e0e1c28083230b4207fc09485990b2e155402e81a902e202142cf4013808e160c034812b00fa07fc09480830026017626e85a500ba099a041c7090b4d01f62d08583008e01a4259404782ee011a03cc01904110156078823a80a302ac1ba801c8043008402888bd00a900fe0f58595007e037c43688a080e700640398069025901ce03987ed02d60c32039c069024e0822034c0730fda0c34034815b0c660194241807d0f760fe424d407380f201cc094855480f304ac26e407383fe0c3409585830b3216941c68583017601cc2cb8013116e09641dc81910f7610ec3be840680d30c340ad82110b06056c3f6807905ee0c6c17c823900d2000c38983430f7617a203cc8670fd901a60ab806900f101ce06880dd0a75017e039809b045202f407b405d806200cc2f0404d82ba2362024c179066a09340748209008f05bc083403989ea0bba01ac3110955006601a801901d204ac01c8107024e011c19a8103093e0c3427e815105aa01740a7827f05ba064410f826f096a23d2023c01901d201143614039803203a41288127047e000c00c8165007203a4034824504aa088415c81fd04c6012200cc20101da049c01a8019066e020c02382ad020e025c0814047820e08140814019806a049c02382ad0162006405b8035024e080408380fb01d204ac02e815104fa00dc249811b07fe1724221818a808f020c00c805f016e00d4093820101d210b4060810701f602a40ec8151009a09f200cc03500be0064074825304d1006602f80470031017e01a804501d2140c09580c7014e017c2f940a781d2031c1968503016e00d40938201025612342ef85ef0bea00dc053810b0235031e05b80e90a0604ac2da805d0b0a031622986a681870e440df8592818300d419a40b7816e00d407480c1061a0ce2060c0c3055a02dc09380ed0402025e02380e90256094c04b82e70181030e01a8127047d02de01a8127073a0cd4058c2b90466052a00cc39d006a03b410083350572) (ReplayFast.packedGroup 6 0x169c21482cf002a002c0fd80068017000400c40078002004c005801b000e1f1200dc001069a017c3bc828305fa03d200bc00100ca169c0d280150016004c00b80198d020d3433d40138002004a005c00100160d3439d40178002019417582cf04be005c12b8052802f00042f5834d06961e8c3bc8785035606ec07882fd057e013c14980550392089400d818c802b00043ef401386021ba2008c2290025003e0008039006204540b4817502ee041401d8047000a1ddc3de87bf0cf203c415e801105d600341f88583098a15a42d280a7067600a2000c001003204fa006c00500da005421e8043018a02f2004c11d0061000600c81410002003400486b30cb207c43584009801a000435a80f7000200341f1807f032205d4334800f001204ca007c0190d19003600080f707d2111c1f183ef020a006402d86530006003c342865f0cda1a9402781bb001a015c17d8115021e1a2a007c00f0cc207c435d400f800601fc17e800f03e219ac027802f02f60fbc34186a30376003402b82fb022a044c344400f8c9e21fc32d40098b0a0f44281400181ee0f8c1f780090002215c082806e8003002402d80f7020a006400781cd03ae000442c83e30fae0bf41f7805703be0454166810f0fc1003e004805b01ee0f8c1f78105001e07c442a8019000207bc17e802700ea1f3c21487d4801f0414035400980b603dc1f583cb07c6041400c800f039a002403187f680130fbc0eb81f1000206ec00487db00ae12b400b811505fa04c408782fb0fc9005e1f7805703be0454166810f0fc5003e02d800301ee0f8c1f781050056018401b80590e8a1f4c02781bb0196003c00b403787ca0e8c1f183ef02b600643a487cd0fd601c400881bb01961c5400b81c501ae00dc025800e8057016c082802b00ba1bbc0f887dc80bb03dc03a83e28057041402d802b000603dc1f4844707c6017417e887f00ea009c3e8402b8006006400086f10e2a07cc015405d8006006402e82fd00ea009c3a1407587de0162013c1bb004d01be02c87d880d7016437540638ede1cbc431804f10ba08a4477406181ee0f8c1f781050dda016602c801080b705d40bb805a80bb000436240538a8e14e402e853a80330064031816900a600b407380a480a70064031816902ea05dc0ad8005018600ec076806100860284029851080c7050c00cc13b00320ce403d83350083018c083401980de04ec0838041027204ec019803b013a06840c1802d055a0abc11c80cd00d60904126801880df04ec01e810680d3001406180a70ad2160c2d2850104f610240a44061800a029c2b485830b4a14042fc877480a70054029404d80c2169a010c15d009a23943ba400780161dec37487b30f7203c400381bd0041019e0ba814280c700f4161403982ea00e202fc6d70f121e0c0b387848073140c002805f018e143401d851305a600e428884ff04f6141c145826b072e05dc19b8509067e086c285820d109500e6033831f0076144c16980c709fe09ec01c839700d2018c24c406982b604f41614039818e09ec27f80630071019e01d8513018e064427f827b04d6141a031c03f0a01017e152802c80770d7c02f81050062067401d802a80bf041c01e860c80b7140c034859700de16d202cc1150061014e06c81b9083e0f3c03b84ba800b00140294047800a03ca021c00502190106002811a807f001411b403d800a042a00fc005003d00ce00280b88063001406d402d800a01e2015c00500cd009e07782bb01ee03f416883e280470fb433d4019830a179418e81a08027026c1a68058800b0ba40328013025200140158019016202a4011810701f6124c1ff83a7088617dc0c581d50106009421380cf04220cdc06f402382ea056c0098019015204a4058802b000a031c06c8177017a160420f8423079e110c2fb81d5012a05a405b40198056004c09480190ab200cc011815b02ea13e403080150ac611d408085648047004c0948019000a0744011802503aa005427c8557017605c437b4023802604a400c8559006600ac011802709f207dc0fc855d077e0cdc23984270abd009e011801303a204a400c8559015e0d842a7855d081e157c126807a8047004c09480190ab200cc01580dd000a158c0a8838d064a057c2a78047005a00742af84b50082027c04c822f0ab5006601580dd002604a40748019004606d41de83b9077e103434a84210062056c08380fb07ba045c1b18369021206dc013807504fa00b419e85ba804f064400981010b8220a4109801d091e02240438505025e009c2b5403188ea0adc2e081010b7d008e00c8013002a14140ba80130032008c2e080150a0a00140ea802b01ba041c07d81d1006215ac01e85b904220d842dd8075096500f62e0838701d2221418a806308b611741fe8411084a045c0a681b7042604240978191007a20a2018c047005a007414485ba8047006400980150a0a03a40158101017616fc011815b00ea041c07d802d0b76236c25a846d032215ec34a8273031100b607586768047004c13381710b51006601580dd000a00640ea80150bee111420084250786124c10c80fb020e056c3b6858100461c240494023870e1e9c0bc851280330b7c00980e90056037409481b500860f741dc83bf01f61a5421081070232056c0848475056e06c40c88019005a16dc0ed80230ba1))) (q (q (ReplayFast.packedGroup 3 0x600084868023232c018400f80021e2a005c0010f25001e0008022800705dc00180ab02ee000c0ad8191033e05d40b48047000a030c00380430366107c22983cf0a2215cc12d80bc800f140403485690b4a0a642c180d9028e12ac181859a800700040ba800300a20d7c00386e70f961f0c04f83510a9a01f429f804d09ed001e000800306be01440ba8169008e00041a7835280070004007817502d2041409d80030dce1cfc3e1809b0039000e01d8191000e0044001800a8023000434086630ca219c4008867a8017000400581d507da1b743d4877f00221cda005c0010dca1cf43e4878700221f02003c065002e) (ReplayFast.packedGroup 2 0x7c001c003001200440128005020e002c07d803d001a160c28085690b4a036428d88e511a50036006803e80230104004c02d066e004c0028009082e00cc08381d3002203ec0078583014e14042b480210b39004e01683370076002420b80330022074c040843f0892001c1458044801f002c01281d5001d)) (q (ReplayFast.packedGroup 1 0x140018175005a00ec12480bb003a00240338107034200f40e9800f1032001c19f8277051e1742004c0c900e6160c2d285a70b3616743dd8034800b) (ReplayFast.packedGroup 0 0x38005000605d401680bb007608440e980010011001e0248002800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14067 : (runProg 6 (evenMask 217) (s14067,get4 s14067 0) p14067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h22 h34 h44 h84 h86 h88 h90 h96 h98 h100 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u114 := (R (R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102) u106 106)
  have u66 := (R (R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102) u106 106)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u98 Z2570 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have good : Claims4 f s14067 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7662 u44 44),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u104 Z2065 104),Z3543,(R (R Z5772 u100 100) u106 106)⟩,⟨(R u15 Z621 15),Z2360,Z3773,(R (R (R Z6763 u68 68) u82 82) u122 122)⟩,⟨(R u84 Z948 84),(R u49 Z2932 49),(R (R (R Z4942 u22 22) u86 86) u100 100),(R Z6986 u70 70)⟩,⟨Z1478,(R u63 Z3265 63),(R (R Z5362 u22 22) u86 86),(R Z7219 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7782 u44 44),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),Z3617,(R (R Z6083 u44 44) u70 70)⟩,⟨Z694,(R u127 (R u79 Z2446 79) 127),Z3849,(R (R Z6837 u68 68) u118 118)⟩,⟨(R u88 Z1162 88),Z3073,(R (R Z5075 u22 22) u86 86),(R (R Z7026 u70 70) u122 122)⟩,⟨(R (R Z1550 u86 86) u96 96),Z3318,(R (R (R Z5378 u22 22) u86 86) u100 100),(R (R Z7260 u44 44) u82 82)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z7814 u110 110) u122 122),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2225,Z3684,(R Z6627 u122 122)⟩,⟨(R u79 Z745 79),(R u49 Z2610 49),(R (R Z4125 u22 22) u86 86),(R (R (R Z6883 u68 68) u118 118) u122 122)⟩,⟨(R (R u90 (R (R Z1339 u74 74) u82 82) 90) u122 122),(R u63 Z3128 63),(R (R Z5148 u100 100) u102 102),(R (R (R Z7052 u74 74) u82 82) u122 122)⟩,⟨Z1765,Z3397,(R (R Z5396 u22 22) u86 86),(R (R (R Z7287 u82 82) u110 110) u116 116)⟩⟩,⟨⟨⟨(R u15 Z524 15),(R (R (R Z7851 u110 110) u118 118) u122 122),(R u15 Z524 15),(R u15 Z524 15)⟩,Z2338,Z3735,(R (R (R Z6730 u68 68) u70 70) u122 122)⟩,⟨(R u15 Z768 15),(R u127 Z2840 127),(R (R Z4791 u22 22) u86 86),(R (R (R Z6912 u44 44) u70 70) u82 82)⟩,⟨Z1404,(R (R (R Z3229 u110 110) u118 118) u122 122),(R (R Z5324 u22 22) u86 86),(R Z7146 u74 74)⟩,⟨Z1894,Z3467,(R Z5465 u100 100),(R (R Z7480 u44 44) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7677 u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u104 (R (R Z2082 u100 100) u102 102) 104),Z3572,(R Z5814 u102 102)⟩,⟨(R u79 Z647 79),Z2364,Z3810,(R (R Z6789 u68 68) u110 110)⟩,⟨Z1023,(R (R Z2991 u26 26) u50 50),(R (R Z4946 u22 22) u86 86),(R Z7001 u70 70)⟩,⟨Z1495,(R u63 Z3269 63),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R (R Z7225 u82 82) u118 118)⟩⟩,⟨⟨⟨Z256,(R (R Z7789 u44 44) u118 118),Z256,Z256⟩,Z2155,Z3642,(R Z6135 u74 74)⟩,⟨(R (R Z721 u70 70) u110 110),(R Z2477 u44 44),Z3863,(R (R Z6869 u44 44) u68 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z3094 u44 44),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R (R Z7030 u44 44) u70 70) u122 122)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3323,(R (R (R Z5382 u22 22) u86 86) u102 102),(R (R Z7264 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z7837 u110 110) u116 116),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,Z2275,Z3699,(R (R Z6703 u116 116) u118 118)⟩,⟨(R u79 Z750 79),(R (R Z2671 u20 20) u50 50),(R (R Z4735 u22 22) u86 86),(R (R Z6892 u70 70) u74 74)⟩,⟨Z1364,Z3177,(R Z5164 u102 102),(R (R Z7105 u74 74) u118 118)⟩,⟨Z1788,Z3417,(R (R Z5406 u22 22) u86 86),(R (R (R Z7291 u82 82) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z2343 u110 110),Z3749,(R (R (R Z6743 u44 44) u68 68) u74 74)⟩,⟨(R u79 Z789 79),Z2859,(R (R Z4796 u22 22) u86 86),(R (R (R Z6916 u70 70) u82 82) u122 122)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R u63 Z3241 63),(R (R (R Z5342 u22 22) u86 86) u100 100),(R (R Z7161 u74 74) u118 118)⟩,⟨(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),Z3493,(R Z5623 u102 102),(R Z7601 u110 110)⟩⟩⟩,⟨⟨⟨⟨Z148,(R (R Z7681 u44 44) u122 122),Z148,Z148⟩,Z2102,Z3579,(R (R Z5959 u68 68) u74 74)⟩,⟨Z676,Z2368,Z3828,(R (R Z6816 u68 68) u118 118)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R u63 Z3024 63),(R (R Z4950 u22 22) u86 86),(R (R Z7006 u70 70) u116 116)⟩,⟨Z1500,(R u63 Z3273 63),(R (R (R Z5370 u22 22) u86 86) u96 96),(R (R Z7234 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7794 u116 116) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2189,Z3660,(R (R Z6219 u82 82) u110 110)⟩,⟨(R u15 Z731 15),(R Z2503 u110 110),Z3873,(R (R (R Z6874 u44 44) u68 68) u110 110)⟩,⟨Z1251,(R (R Z3119 u116 116) u122 122),(R (R Z5084 u22 22) u86 86),(R (R (R Z7035 u70 70) u116 116) u122 122)⟩,⟨(R Z1627 u24 24),Z3328,(R (R (R Z5386 u22 22) u86 86) u102 102),(R (R Z7269 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z2290 u100 100) u106 106),Z3706,(R (R (R Z6714 u68 68) u70 70) u82 82)⟩,⟨(R u15 Z760 15),Z2756,(R Z4761 u106 106),(R (R (R Z6898 u70 70) u74 74) u116 116)⟩,⟨Z1388,Z3196,(R (R Z5315 u22 22) u86 86),(R (R Z7115 u74 74) u116 116)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3437,(R (R Z5411 u22 22) u86 86),(R Z7366 u110 110)⟩⟩,⟨⟨Z576,Z2352,Z3760,(R (R Z6751 u68 68) u82 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z2883 u24 24) u40 40),(R (R Z4905 u22 22) u86 86),(R Z6962 u70 70)⟩,⟨(R u84 Z1429 84),(R u127 Z3250 127),(R (R Z5349 u22 22) u86 86),(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨Z1944,Z3500,(R (R Z5719 u96 96) u102 102),(R Z7621 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u20 20),(R Z7700 u44 44),(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z2109,Z3613,(R (R Z6031 u70 70) u74 74)⟩,⟨Z688,(R u63 (R u15 Z2420 15) 63),Z3832,(R (R Z6827 u68 68) u118 118)⟩,⟨(R Z1153 u24 24),(R u127 Z3051 127),(R Z5008 u96 96),(R (R Z7013 u70 70) u116 116)⟩,⟨Z1516,(R u127 Z3293 127),(R (R (R Z5374 u22 22) u86 86) u100 100),(R (R Z7243 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z7808 u44 44) u110 110),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z2214 u44 44),Z3670,(R Z6587 u110 110)⟩,⟨(R u15 Z741 15),(R u49 Z2595 49),Z3878,(R (R (R Z6879 u68 68) u110 110) u118 118)⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R Z3123 u116 116) u122 122),(R Z5117 u100 100),(R (R Z7045 u74 74) u82 82)⟩,⟨(R Z1631 u24 24),Z3392,(R (R Z5391 u22 22) u86 86),(R (R Z7282 u82 82) u122 122)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u26 26),(R (R (R Z7847 u44 44) u116 116) u122 122),(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,Z2300,Z3719,(R (R (R Z6726 u44 44) u68 68) u70 70)⟩,⟨(R u15 Z764 15),Z2806,(R (R Z4787 u22 22) u86 86),(R (R Z6905 u70 70) u82 82)⟩,⟨Z1393,(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R Z5319 u22 22) u86 86),(R (R Z7140 u44 44) u74 74)⟩,⟨Z1871,Z3456,(R (R Z5415 u22 22) u86 86),(R (R Z7390 u44 44) u118 118)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z2356,Z3764,(R (R (R Z6759 u44 44) u68 68) u82 82)⟩,⟨(R (R (R (R Z889 u2 2) u22 22) u26 26) u50 50),(R u104 (R u88 Z2905 88) 104),(R (R Z4937 u22 22) u86 86),(R Z6976 u70 70)⟩,⟨(R u84 Z1440 84),(R u127 Z3256 127),(R (R (R Z5353 u22 22) u86 86) u100 100),(R (R Z7184 u82 82) u110 110)⟩,⟨(R u104 Z2004 104),Z3524,(R (R (R Z5754 u100 100) u102 102) u106 106),Z7654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7674 u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u104 (R (R Z2077 u100 100) u102 102) 104),Z3553,(R Z5788 u100 100)⟩,⟨(R u15 Z622 15),Z2361,Z3774,(R (R Z6775 u68 68) u110 110)⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),Z2977,(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z6987 u44 44) u70 70)⟩,⟨Z1479,(R u63 Z3266 63),(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),(R Z7221 u82 82)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7783 u110 110),(R u1 Z206 1),(R u1 Z206 1)⟩,Z2142,Z3618,(R (R Z6091 u70 70) u116 116)⟩,⟨Z695,(R u127 (R u79 Z2447 79) 127),Z3854,(R (R Z6852 u68 68) u110 110)⟩,⟨Z1168,Z3082,(R (R Z5076 u22 22) u86 86),(R (R (R Z7027 u44 44) u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3320,(R (R (R Z5379 u22 22) u86 86) u100 100),(R (R Z7261 u82 82) u110 110)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z7815 u116 116) u118 118),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2240,Z3686,(R Z6667 u118 118)⟩,⟨(R u79 Z747 79),Z2653,(R (R Z4127 u22 22) u86 86),(R (R (R Z6884 u70 70) u74 74) u82 82)⟩,⟨(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u122 122),(R u127 Z3153 127),(R (R Z5150 u100 100) u106 106),(R Z7059 u74 74)⟩,⟨Z1770,Z3399,(R (R (R Z5400 u22 22) u86 86) u106 106),(R (R (R Z7288 u82 82) u110 110) u118 118)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2339,Z3739,(R (R (R Z6731 u68 68) u74 74) u82 82)⟩,⟨(R u79 Z785 79),(R u127 Z2841 127),(R (R (R Z4792 u22 22) u86 86) u106 106),(R (R (R Z6913 u70 70) u82 82) u110 110)⟩,⟨Z1413,(R u63 Z3234 63),(R (R Z5325 u22 22) u86 86),(R (R Z7148 u74 74) u110 110)⟩,⟨Z1896,Z3488,(R (R Z5598 u96 96) u100 100),(R (R Z7483 u110 110) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z7678 u44 44) u110 110),(R u1 Z100 1),(R u1 Z100 1)⟩,Z2083,Z3574,(R Z5846 u106 106)⟩,⟨(R u79 Z648 79),Z2365,Z3813,(R (R Z6791 u68 68) u118 118)⟩,⟨(R Z1046 u22 22),Z3018,(R (R Z4947 u22 22) u86 86),(R Z7003 u70 70)⟩,⟨Z1496,(R u63 Z3270 63),(R (R (R Z5367 u22 22) u86 86) u96 96),(R Z7229 u82 82)⟩⟩,⟨⟨⟨Z262,(R (R Z7790 u44 44) u122 122),Z262,Z262⟩,(R (R Z2157 u34 34) u44 44),Z3644,(R Z6139 u74 74)⟩,⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R (R Z2479 u40 40) u44 44),Z3864,(R (R Z6870 u68 68) u110 110)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z3096 u44 44),(R (R Z5080 u22 22) u86 86),(R (R (R Z7031 u70 70) u110 110) u116 116)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3324,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R Z7266 u82 82)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z7838 u110 110) u118 118),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2278,Z3701,(R (R Z6707 u116 116) u122 122)⟩,⟨(R u79 Z751 79),(R u49 Z2706 49),(R Z4740 u96 96),(R (R Z6893 u70 70) u74 74)⟩,⟨Z1366,Z3182,Z5186,(R Z7109 u74 74)⟩,⟨Z1789,Z3418,(R (R Z5407 u22 22) u86 86),(R (R (R Z7292 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z2344 u110 110),Z3756,(R (R (R Z6744 u68 68) u74 74) u110 110)⟩,⟨(R u79 Z791 79),Z2860,(R (R Z4797 u22 22) u86 86),(R (R Z6927 u44 44) u70 70)⟩,⟨(R u90 Z1423 90),(R u63 Z3247 63),(R (R Z5344 u22 22) u86 86),(R (R (R Z7167 u74 74) u110 110) u116 116)⟩,⟨Z1932,Z3495,(R (R (R Z5708 u96 96) u100 100) u102 102),(R Z7603 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z150,(R (R Z7682 u110 110) u116 116),Z150,Z150⟩,Z2104,Z3585,(R (R Z6015 u68 68) u110 110)⟩,⟨Z681,Z2369,Z3829,(R Z6823 u68 68)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R u63 Z3025 63),(R (R Z4951 u22 22) u86 86),(R (R Z7007 u70 70) u118 118)⟩,⟨Z1503,(R u63 Z3274 63),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z7235 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z7795 u116 116) u122 122),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z2210 u44 44),Z3661,(R (R Z6225 u82 82) u118 118)⟩,⟨(R u15 Z732 15),(R u49 Z2515 49),Z3874,(R (R (R Z6876 u44 44) u68 68) u118 118)⟩,⟨(R Z1259 u26 26),(R Z3120 u122 122),(R (R Z5085 u22 22) u86 86),(R (R Z7041 u74 74) u82 82)⟩,⟨(R Z1628 u24 24),Z3352,(R (R (R Z5387 u22 22) u86 86) u102 102),(R (R Z7271 u82 82) u122 122)⟩⟩,⟨⟨⟨Z472,(R (R (R Z7844 u44 44) u110 110) u118 118),Z472,Z472⟩,(R (R Z2292 u100 100) u106 106),Z3708,(R (R Z6718 u68 68) u70 70)⟩,⟨(R u15 Z761 15),Z2767,Z4767,(R (R (R Z6899 u70 70) u74 74) u118 118)⟩,⟨Z1389,Z3197,(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R Z7116 u74 74) u118 118)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3439,(R (R Z5412 u22 22) u86 86),(R Z7368 u118 118)⟩⟩,⟨⟨Z579,Z2353,Z3761,(R (R Z6752 u68 68) u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2884 u24 24) u40 40),(R Z4910 u96 96),(R Z6965 u70 70)⟩,⟨Z1430,(R u127 Z3252 127),(R (R Z5350 u22 22) u86 86),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨Z1977,Z3505,(R (R Z5722 u96 96) u102 102),(R (R Z7623 u44 44) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z7703 u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z2130 u97 97) u106 106) u121 121),Z3614,(R (R Z6035 u70 70) u82 82)⟩,⟨Z689,(R u63 (R u15 Z2421 15) 63),Z3842,(R (R Z6828 u68 68) u122 122)⟩,⟨(R Z1154 u24 24),(R u127 Z3063 127),(R (R Z5012 u100 100) u102 102),(R (R Z7023 u70 70) u110 110)⟩,⟨(R u90 Z1532 90),(R u127 Z3295 127),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R (R Z7244 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z7810 u44 44) u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,Z2217,Z3680,(R Z6595 u118 118)⟩,⟨(R u79 Z742 79),(R u49 Z2597 49),Z3881,(R (R (R Z6880 u68 68) u110 110) u122 122)⟩,⟨(R u90 Z1315 90),(R u63 Z3125 63),(R (R Z5138 u96 96) u100 100),(R (R (R Z7049 u74 74) u82 82) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3393,(R (R Z5393 u22 22) u86 86),(R (R (R Z7283 u44 44) u82 82) u110 110)⟩⟩,⟨⟨⟨(R (R Z485 u2 2) u26 26),(R (R (R Z7848 u44 44) u118 118) u122 122),(R (R Z485 u2 2) u26 26),(R (R Z485 u2 2) u26 26)⟩,Z2317,Z3721,(R (R (R Z6727 u68 68) u70 70) u110 110)⟩,⟨(R u15 Z765 15),(R u63 Z2814 63),(R (R (R Z4788 u22 22) u86 86) u96 96),(R (R Z6906 u70 70) u82 82)⟩,⟨Z1394,(R (R Z3225 u118 118) u122 122),(R (R (R Z5320 u22 22) u86 86) u106 106),(R (R Z7141 u74 74) u110 110)⟩,⟨Z1873,Z3460,(R (R Z5416 u22 22) u86 86),(R (R Z7392 u110 110) u116 116)⟩⟩,⟨⟨(R (R Z615 u68 68) u74 74),Z2357,Z3765,(R (R (R Z6760 u68 68) u82 82) u110 110)⟩,⟨Z917,(R u49 Z2920 49),(R (R Z4939 u22 22) u86 86),(R (R Z6977 u44 44) u70 70)⟩,⟨Z1447,(R u127 Z3257 127),(R (R Z5355 u22 22) u86 86),(R (R Z7187 u82 82) u122 122)⟩,⟨(R u104 Z2009 104),Z3536,(R (R Z5756 u100 100) u102 102),(R Z7655 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7675 u116 116),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u104 (R (R Z2078 u100 100) u102 102) 104),Z3560,(R (R Z5798 u102 102) u106 106)⟩,⟨(R u15 Z630 15),Z2362,Z3793,(R (R Z6777 u68 68) u118 118)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z2989 u26 26) u50 50),(R (R Z4944 u22 22) u86 86),(R (R Z6988 u70 70) u110 110)⟩,⟨Z1480,(R u63 Z3267 63),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R (R Z7223 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7786 u122 122),(R u1 Z211 1),(R u1 Z211 1)⟩,Z2143,Z3619,(R (R Z6099 u70 70) u122 122)⟩,⟨(R (R Z718 u70 70) u74 74),Z2454,Z3860,(R (R Z6854 u68 68) u118 118)⟩,⟨Z1181,Z3086,(R (R (R Z5077 u22 22) u86 86) u96 96),(R (R (R Z7028 u44 44) u70 70) u116 116)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3321,(R (R (R Z5380 u22 22) u86 86) u100 100),(R (R Z7262 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7816 u116 116) u122 122),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2241,Z3688,(R (R Z6683 u44 44) u118 118)⟩,⟨(R u79 Z748 79),Z2664,(R (R (R Z4275 u22 22) u86 86) u100 100),(R (R Z6888 u70 70) u74 74)⟩,⟨Z1341,(R u127 Z3154 127),(R Z5152 u100 100),(R (R Z7066 u74 74) u118 118)⟩,⟨Z1773,Z3412,(R (R (R Z5401 u22 22) u86 86) u106 106),(R (R (R Z7289 u82 82) u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z544 79),Z2340,Z3746,(R (R Z6736 u68 68) u74 74)⟩,⟨(R u79 Z786 79),(R u127 Z2852 127),(R (R Z4793 u22 22) u86 86),(R (R (R Z6914 u70 70) u82 82) u116 116)⟩,⟨(R (R Z1415 u20 20) u26 26),(R u63 Z3237 63),(R (R Z5326 u22 22) u86 86),(R (R Z7150 u74 74) u118 118)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u102 102),Z3489,(R (R Z5599 u96 96) u102 102),(R (R Z7487 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7679 u44 44) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,Z2084,Z3575,Z5869⟩,⟨(R u79 Z660 79),Z2366,Z3823,(R (R Z6813 u44 44) u68 68)⟩,⟨(R Z1048 u22 22),(R u63 Z3019 63),(R (R Z4948 u22 22) u86 86),(R (R Z7004 u44 44) u70 70)⟩,⟨Z1497,(R u63 Z3271 63),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z7232 u82 82)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),(R (R Z7791 u110 110) u116 116),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R (R Z2158 u34 34) u44 44),Z3649,(R (R Z6159 u74 74) u116 116)⟩,⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R u104 Z2497 104),Z3866,(R (R Z6872 u68 68) u118 118)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z3107,(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R (R Z7033 u70 70) u110 110) u122 122)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3325,(R (R (R Z5384 u22 22) u86 86) u102 102),(R (R Z7267 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7840 u116 116) u118 118),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2287,Z3703,(R (R Z6711 u118 118) u122 122)⟩,⟨(R u79 Z757 79),(R u49 Z2707 49),Z4747,(R (R Z6895 u70 70) u74 74)⟩,⟨Z1367,Z3194,Z5192,(R Z7110 u74 74)⟩,⟨Z1791,Z3420,(R (R Z5409 u22 22) u86 86),(R Z7330 u118 118)⟩⟩,⟨⟨Z565,(R Z2345 u110 110),Z3758,(R (R (R Z6746 u68 68) u74 74) u118 118)⟩,⟨(R u79 Z793 79),(R Z2880 u40 40),(R (R Z4798 u22 22) u86 86),(R (R Z6930 u70 70) u118 118)⟩,⟨(R u90 Z1424 90),(R u127 Z3248 127),(R (R (R Z5345 u22 22) u86 86) u106 106),(R (R (R Z7168 u74 74) u110 110) u118 118)⟩,⟨Z1933,Z3496,(R (R (R Z5710 u96 96) u100 100) u106 106),Z7606⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7685 u116 116) u118 118),Z159,Z159⟩,Z2107,Z3589,(R (R Z6023 u68 68) u118 118)⟩,⟨Z682,(R u63 (R u15 Z2411 15) 63),Z3830,(R (R Z6824 u44 44) u68 68)⟩,⟨Z1129,(R u63 Z3037 63),(R Z4982 u102 102),(R (R Z7008 u70 70) u122 122)⟩,⟨Z1504,(R u127 Z3291 127),(R (R (R Z5372 u22 22) u86 86) u96 96),(R (R Z7237 u82 82) u122 122)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z7804 u110 110),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z2211 u44 44),Z3665,(R (R Z6227 u82 82) u118 118)⟩,⟨(R u15 Z735 15),(R u49 Z2518 49),Z3875,(R (R (R Z6877 u44 44) u68 68) u122 122)⟩,⟨(R Z1260 u26 26),(R (R Z3121 u116 116) u122 122),(R (R Z5086 u22 22) u86 86),(R (R Z7042 u74 74) u82 82)⟩,⟨Z1629,Z3357,(R (R (R Z5388 u22 22) u86 86) u102 102),(R (R Z7279 u82 82) u110 110)⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u26 26),(R (R (R Z7845 u44 44) u110 110) u122 122),(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,(R (R Z2294 u100 100) u106 106),Z3710,(R (R Z6719 u68 68) u70 70)⟩,⟨(R u15 Z762 15),(R (R Z2776 u22 22) u50 50),(R (R Z4784 u22 22) u86 86),(R (R (R Z6900 u70 70) u74 74) u122 122)⟩,⟨Z1390,Z3200,(R (R (R Z5317 u22 22) u86 86) u100 100),(R (R Z7117 u74 74) u122 122)⟩,⟨Z1828,Z3445,(R (R Z5413 u22 22) u86 86),(R Z7372 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z2354,Z3762,(R (R Z6755 u68 68) u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z2885 u24 24) u40 40),Z4917,(R (R Z6970 u70 70) u122 122)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R u127 Z3253 127),(R (R Z5351 u22 22) u86 86),(R Z7179 u82 82)⟩,⟨(R Z2001 u40 40),Z3506,(R (R Z5723 u96 96) u102 102),(R (R Z7627 u110 110) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R Z7724 u44 44) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R (R Z2131 u73 73) u97 97) u106 106),Z3615,(R Z6067 u70 70)⟩,⟨Z690,(R u127 (R u79 Z2437 79) 127),Z3847,(R (R Z6834 u44 44) u68 68)⟩,⟨(R u88 Z1156 88),(R (R Z3068 u115 115) u121 121),(R Z5027 u102 102),(R (R Z7024 u70 70) u116 116)⟩,⟨(R u90 Z1533 90),(R u127 Z3296 127),(R (R (R Z5376 u22 22) u86 86) u100 100),(R (R Z7246 u82 82) u118 118)⟩⟩,⟨⟨⟨Z353,(R (R Z7811 u44 44) u122 122),Z353,Z353⟩,Z2218,Z3682,(R Z6599 u122 122)⟩,⟨(R u79 Z743 79),(R u49 Z2598 49),Z3885,(R (R (R Z6881 u68 68) u116 116) u118 118)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R u63 Z3126 63),(R Z5144 u96 96),(R (R (R Z7050 u74 74) u82 82) u116 116)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3394,(R (R Z5394 u22 22) u86 86),(R (R (R Z7284 u44 44) u82 82) u116 116)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R (R Z7849 u110 110) u116 116) u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2318,Z3724,(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨(R u15 Z766 15),(R u63 Z2815 63),(R (R (R Z4789 u22 22) u86 86) u100 100),(R (R Z6908 u70 70) u82 82)⟩,⟨Z1400,(R (R Z3227 u110 110) u118 118),(R (R Z5321 u22 22) u86 86),(R (R Z7143 u74 74) u118 118)⟩,⟨Z1874,Z3463,(R (R Z5417 u22 22) u86 86),(R (R Z7394 u110 110) u122 122)⟩⟩,⟨⟨(R Z616 u68 68),Z2358,Z3767,(R (R (R Z6761 u68 68) u82 82) u116 116)⟩,⟨(R Z940 u20 20),(R u49 Z2921 49),(R (R Z4940 u22 22) u86 86),(R (R Z6978 u70 70) u110 110)⟩,⟨Z1470,(R u127 Z3261 127),(R (R Z5359 u22 22) u86 86),(R (R Z7198 u82 82) u110 110)⟩,⟨Z2029,Z3540,(R (R Z5759 u100 100) u102 102),(R Z7659 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z7676 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u104 (R (R Z2079 u100 100) u102 102) 104),Z3561,(R (R Z5801 u102 102) u106 106)⟩,⟨Z643,Z2363,Z3794,(R Z6781 u68 68)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R Z2990 u26 26) u50 50),(R (R (R Z4945 u22 22) u86 86) u106 106),(R (R Z6991 u70 70) u122 122)⟩,⟨Z1494,(R u63 Z3268 63),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R Z7224 u82 82) u116 116)⟩⟩,⟨⟨⟨Z251,(R (R Z7787 u44 44) u110 110),Z251,Z251⟩,Z2146,Z3620,(R (R Z6103 u74 74) u82 82)⟩,⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R (R Z2475 u40 40) u44 44),Z3861,(R (R Z6861 u68 68) u118 118)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z3092 u44 44),(R (R (R Z5078 u22 22) u86 86) u100 100),(R (R (R Z7029 u44 44) u70 70) u118 118)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3322,(R (R (R Z5381 u22 22) u86 86) u100 100),(R (R Z7263 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z7834 u44 44) u116 116),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z2274,Z3697,(R (R Z6691 u110 110) u116 116)⟩,⟨(R u79 Z749 79),(R (R Z2670 u20 20) u50 50),(R (R Z4593 u102 102) u106 106),(R (R Z6889 u70 70) u74 74)⟩,⟨Z1356,(R u127 Z3166 127),(R Z5155 u100 100),(R (R Z7067 u74 74) u122 122)⟩,⟨Z1774,Z3413,(R (R Z5405 u22 22) u86 86),(R (R (R Z7290 u82 82) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z545 79),(R Z2342 u110 110),Z3747,(R (R Z6737 u68 68) u74 74)⟩,⟨(R u79 Z788 79),(R (R Z2855 u115 115) u117 117),(R (R Z4795 u22 22) u86 86),(R (R (R Z6915 u70 70) u82 82) u118 118)⟩,⟨(R (R Z1418 u20 20) u26 26),(R u63 Z3238 63),(R (R (R Z5341 u22 22) u86 86) u96 96),(R (R Z7151 u74 74) u122 122)⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),Z3491,(R (R Z5610 u100 100) u106 106),Z7599⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z7680 u44 44) u118 118),Z146,Z146⟩,Z2087,Z3577,(R (R Z5955 u68 68) u70 70)⟩,⟨Z671,Z2367,Z3826,(R (R Z6814 u68 68) u110 110)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R u63 Z3023 63),(R (R Z4949 u22 22) u86 86),(R (R Z7005 u70 70) u110 110)⟩,⟨Z1499,(R u63 Z3272 63),(R (R (R Z5369 u22 22) u86 86) u96 96),(R (R Z7233 u44 44) u82 82)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),(R (R Z7793 u110 110) u122 122),(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,(R (R Z2162 u34 34) u44 44),Z3651,(R Z6203 u82 82)⟩,⟨(R u15 Z728 15),(R u104 Z2498 104),Z3868,(R (R Z6873 u68 68) u122 122)⟩,⟨Z1235,Z3116,(R (R Z5082 u22 22) u86 86),(R (R (R Z7034 u70 70) u116 116) u118 118)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3327,(R (R (R Z5385 u22 22) u86 86) u102 102),(R (R Z7268 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7842 u118 118) u122 122),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z2289 u100 100) u106 106),Z3704,(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨(R u15 Z759 15),Z2755,(R (R Z4752 u22 22) u86 86),(R (R (R Z6897 u70 70) u74 74) u110 110)⟩,⟨Z1369,Z3195,(R (R Z5314 u22 22) u86 86),(R (R Z7114 u74 74) u110 110)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z3434,(R (R Z5410 u22 22) u86 86),(R Z7365 u44 44)⟩⟩,⟨⟨Z567,Z2349,Z3759,(R (R (R Z6747 u68 68) u74 74) u122 122)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z2882 u24 24) u40 40),(R Z4855 u96 96),(R (R Z6931 u70 70) u122 122)⟩,⟨(R u84 Z1428 84),(R u127 Z3249 127),(R (R Z5348 u22 22) u86 86),(R (R (R Z7170 u74 74) u116 116) u118 118)⟩,⟨Z1934,Z3498,(R (R Z5717 u96 96) u102 102),(R Z7620 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u20 20),(R (R Z7686 u116 116) u122 122),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,Z2108,Z3591,(R (R Z6027 u68 68) u122 122)⟩,⟨Z687,(R u63 (R u15 Z2417 15) 63),Z3831,(R (R Z6825 u68 68) u110 110)⟩,⟨(R Z1150 u24 24),(R u127 Z3050 127),(R (R Z5003 u96 96) u102 102),(R Z7010 u70 70)⟩,⟨Z1510,(R u127 Z3292 127),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R Z7239 u82 82)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z7807 u122 122),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z2212 u44 44),Z3666,(R (R Z6231 u82 82) u122 122)⟩,⟨(R u15 Z738 15),(R (R u49 Z2524 49) u50 50),Z3876,(R (R (R Z6878 u68 68) u110 110) u116 116)⟩,⟨(R u90 Z1262 90),(R Z3122 u116 116),(R (R Z5087 u22 22) u86 86),(R (R Z7044 u74 74) u82 82)⟩,⟨(R Z1630 u24 24),Z3378,(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z7281 u82 82) u118 118)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u26 26),(R (R (R Z7846 u44 44) u116 116) u118 118),(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,Z2295,Z3716,(R (R Z6720 u68 68) u70 70)⟩,⟨(R u15 Z763 15),(R (R Z2778 u22 22) u50 50),(R (R Z4786 u22 22) u86 86),(R (R Z6904 u70 70) u82 82)⟩,⟨Z1392,Z3201,(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z7139 u74 74)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),Z3452,(R (R Z5414 u22 22) u86 86),(R (R Z7389 u44 44) u116 116)⟩⟩,⟨⟨(R Z590 u44 44),Z2355,Z3763,(R (R Z6756 u68 68) u82 82)⟩,⟨(R (R (R (R Z887 u2 2) u20 20) u22 22) u50 50),(R u104 (R u88 Z2895 88) 104),Z4920,(R Z6973 u70 70)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R u127 Z3254 127),(R (R (R Z5352 u22 22) u86 86) u96 96),(R (R Z7183 u44 44) u82 82)⟩,⟨(R Z2002 u40 40),Z3517,(R Z5747 u96 96),(R (R Z7630 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z7730 u116 116) u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),Z3616,(R Z6079 u70 70)⟩,⟨Z691,(R u127 (R u79 Z2443 79) 127),Z3848,(R (R Z6835 u68 68) u110 110)⟩,⟨(R u88 Z1161 88),Z3071,(R (R Z5073 u22 22) u86 86),(R (R Z7025 u70 70) u118 118)⟩,⟨(R u90 Z1545 90),Z3317,(R (R (R Z5377 u22 22) u86 86) u100 100),(R Z7257 u82 82)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z7812 u110 110) u116 116),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2219,Z3683,(R Z6615 u110 110)⟩,⟨(R u79 Z744 79),(R u49 Z2609 49),Z3886,(R (R (R Z6882 u68 68) u116 116) u122 122)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u122 122),(R u63 Z3127 63),(R Z5147 u96 96),(R (R (R Z7051 u74 74) u82 82) u118 118)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3395,(R (R Z5395 u22 22) u86 86),(R (R (R Z7285 u44 44) u82 82) u118 118)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R (R Z7850 u110 110) u116 116) u122 122),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2319,Z3733,(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨(R u15 Z767 15),(R u63 Z2826 63),(R (R (R Z4790 u22 22) u86 86) u102 102),(R (R Z6911 u70 70) u82 82)⟩,⟨Z1401,(R (R (R Z3228 u110 110) u118 118) u122 122),(R (R Z5323 u22 22) u86 86),(R (R Z7144 u74 74) u122 122)⟩,⟨Z1893,Z3465,(R (R Z5455 u96 96) u102 102),(R (R Z7396 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z2359,Z3771,(R (R (R Z6762 u68 68) u82 82) u118 118)⟩,⟨(R Z941 u20 20),(R u49 Z2927 49),(R (R (R Z4941 u22 22) u86 86) u96 96),(R (R Z6981 u70 70) u122 122)⟩,⟨Z1471,(R u127 Z3263 127),(R (R Z5360 u22 22) u86 86),(R Z7218 u82 82)⟩,⟨(R u104 Z2064 104),Z3542,(R (R Z5769 u100 100) u106 106),Z7661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14067 ok14067)
