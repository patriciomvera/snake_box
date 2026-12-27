import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 7453250294686092181516) (lf 57349)) (node (lf 1564827) (lf 7379400270195359711248) (lf 1098981670956892220) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 900815588086579246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 860288695038050342) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143287027277828) (lf 3473723) (lf 6936777493816350752788) (lf 9740205143287027277828)) (node (lf 58827026554891) (lf 864776894657298456) (lf 58827026554891) (lf 58827026554891)) (node (lf 120410416439435) (lf 981890277923455040) (lf 120410416439435) (lf 120410416439435)) (node (lf 16108044516) (lf 1004418177973239864) (lf 16108044516) (lf 16108044516))) (node (node (lf 2214731789) (lf 3482023) (lf 7969822192339821985828) (lf 2214731789)) (node (lf 16443138213) (lf 981897974504865816) (lf 16443138213) (lf 16443138213)) (node (lf 51132995625029) (lf 122608700391487) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 990910678095855704) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644179) (lf 10939367468) (lf 8117477213021594533930) (lf 3959644179)) (node (lf 138001394393267) (lf 9298275991627431346204) (lf 138001394393267) (lf 138001394393267)) (node (lf 16644776136) (lf 1004423672578670604) (lf 16644776136) (lf 16644776136)) (node (lf 17249050845) (lf 990893079265738760) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1138823) (lf 3522845) (lf 828739304229896204) (lf 1138823)) (node (lf 4362346513) (lf 981863889644126224) (lf 972886378143219782) (lf 4362346513)) (node (lf 113812943986823) (lf 864791189650931766) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258149) (lf 105014501376038) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3342661) (lf 7969840197942238478356) (lf 13624270987)) (node (lf 33538124849165) (lf 117653515894808) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 1135017065582264392) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 972882535489667132) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3391869) (lf 7748542328248197529636) (lf 10403094675)) (node (lf 1098981675118133396) (lf 864776894657429532) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1761367) (lf 122606955347976) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 828739301008310280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143888187405) (lf 864793393975787578) (lf 1098976173398753330) (lf 18143888187405)) (node (lf 68723570860061) (lf 102260219002924) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855819) (lf 1004403881905946644) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1098986069003108360) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7969903243938975268876) (lf 4630618117)) (node (lf 1351717) (lf 864770298930003984) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 9150666024534118629430) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 990896932791222314) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136196747268) (lf 3227987) (lf 9002956945263654748180) (lf 81000834017453136196747268)) (node (lf 1581231) (lf 864793387331960856) (lf 1581231) (lf 1581231)) (node (lf 5302231057) (lf 963883575726948428) (lf 5302231057) (lf 5302231057)) (node (lf 7718199347) (lf 1004423676336767044) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 837759150552727568) (lf 9002812839971183280166) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 8855274910680699322396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 120952453586952) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315055288) (lf 909808493555515400) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572230805) (lf 109964249694280) (lf 8117459206319666413624) (lf 121506572230805)) (node (lf 16980091037) (lf 1135017065582231596) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 122605479460884) (lf 8389369941) (lf 8389369941)) (node (lf 8658034753) (lf 134148204068872) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 7231862348601457147924) (lf 2617368583)) (node (lf 12282290311) (lf 1116971880478769168) (lf 12282290311) (lf 12282290311)) (node (lf 118760746303684) (lf 1116994970223018042) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266859) (lf 990896933328093234) (lf 8255266859) (lf 8255266859))) (node (node (lf 5301985295) (lf 3473761) (lf 7969759141945038684196) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 927851479636181016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033618231379) (lf 963883575726997582) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 1099000917913403462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 117660831105048) (lf 6936804527508742930474) (lf 14429905047)) (node (lf 16711622839) (lf 85767544733724) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882073) (lf 1004400582834143244) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 846767993437601800) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 138549404860500) (lf 882808888037507132) (lf 8117414157133615939732)) (node (lf 11806492703664705568800) (lf 1080983764853276716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827035) (lf 1004411579561197604) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 7453223273088327909388) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548869) (lf 3277077) (lf 9002776796880513089548) (lf 548869)) (node (lf 1826967) (lf 8043483056850111528976) (lf 8117477227315245695044) (lf 1826967)) (node (lf 109964384813188) (lf 1116988373153185838) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990887) (lf 882810541465698342) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3350935) (lf 7231952420594004721684) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 85767544340504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 8855365002464456196160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 1004423675531460664) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 3277173) (lf 7231970443788607258660) (lf 10805715085)) (node (lf 16443220153) (lf 117653516222488) (lf 16443220153) (lf 16443220153)) (node (lf 46734814781461) (lf 14966128703) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 1098997069152944216) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 131952334995500) (lf 990885383489945642) (lf 10537361547)) (node (lf 138001260109979) (lf 900815587817930796) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398278171) (lf 1098983321835044876) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664395965) (lf 891816085010481160) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204363) (lf 3473695) (lf 7969840193544191967244) (lf 1204363)) (node (lf 12953329821) (lf 9150368766067990708240) (lf 9002983996548232970314) (lf 12953329821)) (node (lf 118211393151111) (lf 7896107283534492270646) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007269) (lf 860285396771553322) (lf 2007269) (lf 2007269))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7748515297854340235284) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 819750793317302296) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302181903) (lf 9298086864632337252424) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 105015977771068) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3383707) (lf 9002920925262728740900) (lf 14161207443)) (node (lf 31339772796951) (lf 981870486713892892) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 105015977410568) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445145505848) (lf 972854491231649800) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 7969840217733447778360) (lf 33537050976269)) (node (lf 68723570745373) (lf 900825483422728236) (lf 68723570745373) (lf 68723570745373)) (node (lf 8191345281055680184474) (lf 1004410478975811604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1098987168514752520) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 7969939272735994298380) (lf 10000375941)) (node (lf 1315106069256880132) (lf 900799095412162576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4899512329) (lf 8855301948771138011194) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 1098983323848310826) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 3359063) (lf 990873288862040084) (lf 702640716170477700)) (node (lf 1581201) (lf 981886979388424216) (lf 1581201) (lf 1581201)) (node (lf 647185) (lf 1135020364117164108) (lf 647185) (lf 647185)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 89619861962768) (lf 846767996390572070) (lf 1677910023)) (node (lf 1515577) (lf 864776895462899740) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 14966128648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 81370839941128) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 1135017068199903304) (lf 8117477220718175928376) (lf 88521223348365)) (node (lf 516155) (lf 119852807847980) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 1004393987374891044) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 7748299120674179547148) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 8117306064141126238228) (lf 11208351879)) (node (lf 1368229) (lf 8043708236831480463376) (lf 1368229) (lf 1368229)) (node (lf 50033081294923) (lf 9298276008120105762874) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056427) (lf 1098976173398417458) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 3162467) (lf 6936777502612443775012) (lf 11745222795)) (node (lf 12550824083) (lf 1080973869248479256) (lf 12550824083) (lf 12550824083)) (node (lf 102158438002440724053245970) (lf 1135020364117213262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 1004423676739420234) (lf 16712114419) (lf 16712114419))) (node (node (lf 18143619751945) (lf 837759151358033948) (lf 828755796904312874) (lf 18143619751945)) (node (lf 16711688377) (lf 1116978477548535836) (lf 16711688377) (lf 16711688377)) (node (lf 48933972287513) (lf 1004406080392364044) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727732084829) (lf 846770192460890120) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270363) (lf 819734300642705424) (lf 7969903270327254335548) (lf 270363)) (node (lf 565315) (lf 1135043453861691436) (lf 565315) (lf 565315)) (node (lf 1056861) (lf 1004418176631062564) (lf 1056861) (lf 1056861)) (node (lf 3326211) (lf 738667311682322444) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 9002812825677532119052) (lf 155659)) (node (lf 1318945) (lf 783705503087034384) (lf 9002956971651933814852) (lf 1318945)) (node (lf 56630687948871) (lf 7084387493895012302902) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 909832139229970470) (lf 1925315) (lf 1925315))) (node (node (lf 5033385995) (lf 3473729) (lf 7969822183543728963604) (lf 5033385995)) (node (lf 837765199679471754) (lf 1134992876326060056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755211) (lf 1135012667535818816) (lf 6241755211) (lf 6241755211)) (node (lf 7449927727) (lf 1099000916973879352) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 3375481) (lf 9002857874867945439268) (lf 1812111379)) (node (lf 12684927125) (lf 138546787287064) (lf 12684927125) (lf 12684927125)) (node (lf 51133264076821) (lf 105013292728328) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 1098999268176199772) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 138549404860460) (lf 9002839868166017318962) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 100060658843692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 860278798225293332) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 990895278289027080) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7305793435686459179020) (lf 7158066364012550996100)) (node (lf 303139) (lf 9150404794865009737744) (lf 972892975212986450) (lf 303139)) (node (lf 8486466154191170060422) (lf 100061195894838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 882810541734133802) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3244363) (lf 9002893894868871446548) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 95662612267032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 1135017065582329928) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974511) (lf 1004411581708681284) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 3539327) (lf 972867686445547556) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 6715398554930970476572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 108864469516296) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 738671705165299720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85835946946058649289785356) (lf 105564055699520) (lf 7453367412465659838520) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 1116998268757737516) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 1004413777510744084) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 972892974139195400) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 8117540246923703418892) (lf 13221666949)) (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 7600959380553625829434) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960349040712) (lf 1004410480989077554) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 85771571798148) (lf 3391835) (lf 6789149506826970382372) (lf 85771571798148)) (node (lf 131954281660560) (lf 105558217064472) (lf 131954281660560) (lf 131954281660560)) (node (lf 925773) (lf 136347495596108) (lf 925773) (lf 925773)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 1134996725959720976) (lf 9002893904764476096550) (lf 5838659603)) (node (lf 66524816023577) (lf 9150449837458353291292) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106603593) (lf 1004384090159480844) (lf 48934106603593) (lf 48934106603593)) (node (lf 8255135803) (lf 828752495148040200) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 138549404860492) (lf 8117540271112959230008) (lf 121506840682637)) (node (lf 1564859) (lf 113255335444524) (lf 1564859) (lf 1564859)) (node (lf 68725718491165) (lf 1004400584444756004) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018049) (lf 9002677717688710758412) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 7231871355800711905300) (lf 13356032135)) (node (lf 12349391012) (lf 981863889644453904) (lf 12349391012) (lf 12349391012)) (node (lf 50033081278475) (lf 7896107289032050409536) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1004406083345154104) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892968591) (lf 3178857) (lf 7969795170742057713700) (lf 13892968591)) (node (lf 12685090995) (lf 5637767192) (lf 12685090995) (lf 12685090995)) (node (lf 981902380672499858) (lf 1117010363385823316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114405) (lf 972892981051457618) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188937) (lf 1134996726765027356) (lf 7748479281151949111338) (lf 31338296188937)) (node (lf 67624059232299) (lf 8043708243428550230044) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901657) (lf 1004411577950584844) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227619388) (lf 1098971775351734280) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10551816850932691550222) (lf 927820693310210064) (lf 7969939299124273365052) (lf 10551816850932691550222)) (node (lf 1614019) (lf 8043600166933097791534) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1004423674189283364) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 6936723446222775697420) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 7453313345080875483148) (lf 1138821)) (node (lf 270365) (lf 900799095143497744) (lf 990899677141106756) (lf 270365)) (node (lf 98531217785703672605851654) (lf 9297996782744185028662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 972882534013272102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3178821) (lf 7231970434992514236436) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 105557411594264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 109956800544840) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 1004411581171810364) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422773267) (lf 3539321) (lf 8117450188125295378468) (lf 3422773267)) (node (lf 846777896962130068) (lf 1135026961187029016) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 64327672045637) (lf 122606552645640) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 666609712007053320) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286173) (lf 864791194952532022) (lf 9002902918560800620594) (lf 1286173)) (node (lf 35738222026781) (lf 1135007169977434156) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733439179) (lf 860285395295158292) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 945863679390810120) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 882782499758440460) (lf 2483101701)) (node (lf 1351843) (lf 9297996761853464100880) (lf 1098993765584797778) (lf 1351843)) (node (lf 57729259987013) (lf 8855364996966898057270) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1004413778987139114) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3490127) (lf 9002920916466635718676) (lf 42334217805837)) (node (lf 11745419407) (lf 100060658843672) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 9150666034429723279432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 79169333690384) (lf 1098968476817358884) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 7084387479601361141788) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 115461539381256) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 828743699054886920) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663780156267462668) (lf 109962102145096) (lf 882806689014251576) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 109956800512044) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241869853) (lf 1004421474092253204) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 118754235842568) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 9003001976861882023948) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 79170474967056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125765) (lf 927843783054819386) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1004413779524010034) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3318163) (lf 6567806592340562624548) (lf 3154239499)) (node (lf 63225878437907) (lf 1080969471201902616) (lf 63225878437907) (lf 63225878437907)) (node (lf 598033) (lf 1117012562409111628) (lf 598033) (lf 598033)) (node (lf 66528306159701) (lf 1004423676470984774) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159251) (lf 109964249595928) (lf 9002956955159259398182) (lf 12282159251)) (node (lf 12953526455) (lf 900805693018800156) (lf 12953526455) (lf 12953526455)) (node (lf 8120901719) (lf 1004393985764278284) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 972867685371379720) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 119852807913507) (lf 9003002001051137835064) (lf 121508719730837)) (node (lf 11806208975238779568160) (lf 136347495596076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138553297944732) (lf 1004406082002976804) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 6789140486433576091660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 3309881) (lf 6789167512429386874900) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 9150566924451595370512) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 9298059838636526469184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980517099) (lf 1004411580903374904) (lf 16980517099) (lf 16980517099))) (node (node (lf 1140973581) (lf 3539307) (lf 6936804524210208047140) (lf 1140973581)) (node (lf 12685041829) (lf 136347495530520) (lf 12685041829) (lf 12685041829)) (node (lf 51133264076883) (lf 1135026961187029076) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147495) (lf 115461539561554) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252200188107210760) (lf 102265520603180) (lf 9002857878166480322602) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 1116978477548601372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564376776) (lf 1004418175020449804) (lf 14564376776) (lf 14564376776)) (node (lf 16980599029) (lf 882806686598234120) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564833) (lf 1116971880478343184) (lf 972880880585080892) (lf 1564833)) (node (lf 1613893) (lf 864786791067549742) (lf 1613893) (lf 1613893)) (node (lf 876579) (lf 1099000915631702052) (lf 876579) (lf 876579)) (node (lf 3522827) (lf 9002758782482003574796) (lf 3522827) (lf 3522827)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 7969759128750899150860) (lf 90117)) (node (lf 1826971) (lf 702640711807500304) (lf 7969885260326791331908) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 7600959373956556062766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1004403883113906214) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3506491) (lf 7969795161945964691476) (lf 1138699)) (node (lf 58827831861259) (lf 900805692213133336) (lf 58827831861259) (lf 58827831861259)) (node (lf 129206509461643) (lf 1080969471202000960) (lf 129206509461643) (lf 129206509461643)) (node (lf 16913400042) (lf 972882535221231672) (lf 16913400042) (lf 16913400042))) (node (node (lf 2214731785) (lf 3539313) (lf 8117396144929766834212) (lf 2214731785)) (node (lf 16443138197) (lf 1080977167783411736) (lf 16443138197) (lf 16443138197)) (node (lf 64327672045651) (lf 122608834625599) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1004423677678944344) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 5100822572) (lf 8117513241818613563434) (lf 6107389979)) (node (lf 103916399583387) (lf 819750793317302316) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 105012756545548) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 101162049536008) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1204359) (lf 3359007) (lf 9002839847275296391180) (lf 1204359)) (node (lf 270353) (lf 1080943082922672144) (lf 990900776652734534) (lf 270353)) (node (lf 127008023060679) (lf 8855301946572114755638) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 122606687420454) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3162439) (lf 8117414150532183326740) (lf 11476885643)) (node (lf 1351112876580225036) (lf 131948911886360) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1695823) (lf 927851480038883400) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1004421476776607804) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3416479) (lf 7969903257133114802212) (lf 12013707411)) (node (lf 1098981675520786580) (lf 900805692213264412) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 48934106587207) (lf 105015306240008) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024313) (lf 846753699786227720) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 33537319477269) (lf 900822190994817082) (lf 7231970454783723536440) (lf 33537319477269)) (node (lf 35738221912093) (lf 1080966172666970156) (lf 35738221912093) (lf 35738221912093)) (node (lf 120410684874907) (lf 860290892853379092) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 972886377069330440) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 8117477196528920117260) (lf 2483200005)) (node (lf 1315075282931302404) (lf 8855301925681393827856) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259986953) (lf 7379562422871689527354) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1004423674591936554) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3277139) (lf 8117540251321749930004) (lf 86321394720907)) (node (lf 1433745) (lf 900822184887795736) (lf 1433745) (lf 1433745)) (node (lf 647241) (lf 981897974504865868) (lf 647241) (lf 647241)) (node (lf 16577896691) (lf 107764958167108) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771907383428) (lf 864780748316999696) (lf 6936804525309719674918) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 120959097602056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410180837560) (lf 945837291111350280) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 103914386186381) (lf 963880284506996808) (lf 891813888269008952) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 113254932774956) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6241820701) (lf 1098983322371915796) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 6051198665889813790732) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 7453223277486374420500) (lf 4764852231)) (node (lf 15503646887) (lf 1134986279256686608) (lf 15503646887) (lf 15503646887)) (node (lf 14497161414) (lf 1135009369000935482) (lf 14497161414) (lf 14497161414)) (node (lf 7181262891) (lf 1004423675128807474) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 3490145) (lf 8117333094534983532580) (lf 9731956875)) (node (lf 12550856883) (lf 109956800512024) (lf 12550856883) (lf 12550856883)) (node (lf 63228026216531) (lf 981897974504915022) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 1004418179181199434) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870385950048390) (lf 136352529055768) (lf 7231952432688632627242) (lf 963870385950048390)) (node (lf 1581241) (lf 963856087936237596) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 860288693293219852) (lf 5973385289) (lf 5973385289)) (node (lf 16846119099) (lf 972868784883023880) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 1135026963804553306) (lf 9002893916859104002108) (lf 8117414157133615939724)) (node (lf 12953559225) (lf 1117012562409111596) (lf 12953559225) (lf 12953559225)) (node (lf 1827031) (lf 909832139095752740) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 7748371178268217606156) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 6789203536828359393292) (lf 90119)) (node (lf 1564815) (lf 8855139796094808195088) (lf 7969939303522319876164) (lf 1564815)) (node (lf 1026930679425286276) (lf 1080959575597416494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 1004410480183771174) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3375425) (lf 7305739396888977145876) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 981870486713761816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 9150512907644345892928) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 105015709335608) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170764) (lf 3309941) (lf 7969840206738331500580) (lf 87970662170764)) (node (lf 12416491669) (lf 119852807913496) (lf 12416491669) (lf 12416491669)) (node (lf 64327135158293) (lf 105012755791880) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 1099000919121363032) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 136350381572140) (lf 9003001993354556440618) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 837769590141796396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978123) (lf 1099000914021089292) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980353213) (lf 909830483788398600) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1335435) (lf 3490079) (lf 8117414146134136815628) (lf 1335435)) (node (lf 12953329809) (lf 7084369458605781860368) (lf 990902975675990090) (lf 12953329809)) (node (lf 8486466157489772093634) (lf 8855337975369133785142) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876165) (lf 860288695306485802) (lf 1876165) (lf 1876165))) (node (node (lf 1155085) (lf 3342663) (lf 7969876226739257507860) (lf 1155085)) (node (lf 61026049810447) (lf 837765192095219736) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 963880277192114248) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211049) (lf 122608163815484) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013756563) (lf 3408255) (lf 8117513238520078680100) (lf 12013756563)) (node (lf 30239992635415) (lf 1080949679992438812) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617969311018801217558) (lf 122608163454984) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 136905775554777) (lf 990868890009567240) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237020685) (lf 1135009371618508858) (lf 846777891995222072) (lf 51129237020685)) (node (lf 11658630518499585654812) (lf 105558217064492) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 9224371956933029675162) (lf 891817739512496148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 945866977925742600) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 8117513225325939146764) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 7600959357463881646096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 9150449853951027707962) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 860288695843356722) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 79174300680324) (lf 3424599) (lf 9003001981259928535060) (lf 79174300680324)) (node (lf 1974465) (lf 1116994970222805016) (lf 1974465) (lf 1974465)) (node (lf 7583948817) (lf 117653516222540) (lf 7583948817) (lf 7583948817)) (node (lf 16577880275) (lf 909835989198389318) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 927831143100301328) (lf 9002857875967457067046) (lf 3691192343)) (node (lf 35737953558553) (lf 864776895999770652) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 134153237331976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 1098959680723648520) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914654638229) (lf 5637767203) (lf 7969939296925250109496) (lf 103914654638229)) (node (lf 516151) (lf 131948912148524) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 860280998322323492) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050865) (lf 7969660049559096819724) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 9002749779680795328532) (lf 13355835527)) (node (lf 12416508069) (lf 8855364976076177129488) (lf 12416508069) (lf 12416508069)) (node (lf 58829174317131) (lf 900825483691229248) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925323) (lf 1098983324385181746) (lf 1925323) (lf 1925323))) (node (node (lf 13892706443) (lf 3195235) (lf 7231925407792333471780) (lf 13892706443)) (node (lf 16308986035) (lf 1117002666804314136) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020455122562727954) (lf 9150666037728258162766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 111063493050442) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 864780749122306076) (lf 9002839863767970807850) (lf 31337759285257)) (node (lf 1531963) (lf 1134992876326453276) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 882810539720867852) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889558109) (lf 909820588183601160) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270351) (lf 864770297587499024) (lf 8117477222917199183932) (lf 270351)) (node (lf 581699) (lf 6863008546213539004462) (lf 581699) (lf 581699)) (node (lf 761889) (lf 972882533879054372) (lf 761889) (lf 761889)) (node (lf 3178761) (lf 9002749775282748817420) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 6936804511016068513804) (lf 286739)) (node (lf 2214830105) (lf 819734300642869264) (lf 8117540277710028996676) (lf 2214830105)) (node (lf 47834057990151) (lf 837769591886659638) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 1004413778718703654) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3506497) (lf 8117396136133673811988) (lf 5033517067)) (node (lf 1053944579064422562) (lf 95660598984728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167996941) (lf 9150666030031676768320) (lf 5167996941) (lf 5167996941)) (node (lf 7449731119) (lf 882810542942093372) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3424633) (lf 7453367401470543560740) (lf 3422724115)) (node (lf 16443220133) (lf 1080981565829988376) (lf 16443220133) (lf 16443220133)) (node (lf 64327403610181) (lf 122605478772744) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 1099000919389798492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 864786790463569966) (lf 846774593460338738) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 100061195714604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694811) (lf 1004393986301149204) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007735) (lf 103361072824328) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3227941) (lf 7453367388276404027404) (lf 1089541)) (node (lf 319523) (lf 7084387473004291375120) (lf 9002984000946279481426) (lf 319523)) (node (lf 8486466157489704943750) (lf 1116992771199696950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 1004410480452206634) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3260747) (lf 9002902902068126203924) (lf 42333143965709)) (node (lf 11745452199) (lf 1116988373152940056) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717199) (lf 8855401035659521736776) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105585) (lf 909834889686761540) (lf 2105585) (lf 2105585))) (node (node (lf 46730922074131) (lf 10939293740) (lf 9002983975657512042532) (lf 46730922074131)) (node (lf 93696104730988573316399126) (lf 7084369465202851627036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415315) (lf 122608834625544) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283577) (lf 747678904554258440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127537679366701088780) (lf 1080969474624847936) (lf 7748515317645549535288) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 1135012667535654956) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241869909) (lf 945860935041040404) (lf 6241869909) (lf 6241869909)) (node (lf 1958079) (lf 990907372917112840) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 972854492306014220) (lf 13221798021)) (node (lf 30239724199943) (lf 9150485859658302554128) (lf 30239724199943) (lf 30239724199943)) (node (lf 5973286921) (lf 8855337977568157040698) (lf 5973286921) (lf 5973286921)) (node (lf 13282196222757368004680) (lf 891817741525762098) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140973575) (lf 3440987) (lf 6936723459416915230756) (lf 1140973575)) (node (lf 1466419) (lf 927847081589604376) (lf 1466419) (lf 1466419)) (node (lf 630801) (lf 138546787287116) (lf 630801) (lf 630801)) (node (lf 16309182643) (lf 972886383981690950) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175943) (lf 10939105304) (lf 8117459196424061763622) (lf 3691175943)) (node (lf 1405189058732695606) (lf 9298023790048298139676) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526426882133) (lf 860277698176778252) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599027) (lf 846766893925957640) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 113255335444515) (lf 972878681561825336) (lf 121508719763613)) (node (lf 1564855) (lf 1080977167783411756) (lf 1564855) (lf 1564855)) (node (lf 139103053766813) (lf 860288694903832612) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 6125057699778824273932) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 891803995751956615) (lf 3178809) (lf 7453232284685629177876) (lf 891803995751956615)) (node (lf 1400875) (lf 1080943082922999824) (lf 1400875) (lf 1400875)) (node (lf 58829174300683) (lf 8043681241621995257920) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 882810542673657912) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 8117369123332002562084) (lf 7600842263877932630150)) (node (lf 12416606373) (lf 117653516156952) (lf 12416606373) (lf 12416606373)) (node (lf 1089988771729391762) (lf 1135024762163740756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 1004421478253002834) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846089) (lf 95662008287276) (lf 7969840210036866383914) (lf 48932092846089)) (node (lf 32439015923739) (lf 8855364982673246896156) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 909832137485139980) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672658288700) (lf 846774590507466760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 79170474541072) (lf 8117513251714218213436) (lf 1319067)) (node (lf 1630403) (lf 7084387489496965791790) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 105014367158308) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7453232280287582666764) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 7748461250260765179916) (lf 1204357)) (node (lf 2214797329) (lf 79169937834000) (lf 9003002007648207601732) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1004421475300212774) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3195205) (lf 7305757411287486660628) (lf 11476770955)) (node (lf 33538124898341) (lf 109955994976280) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241755205) (lf 981894675969966152) (lf 6241755205) (lf 6241755205)) (node (lf 16175194287) (lf 909832140706365500) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570256915) (lf 3187075) (lf 882795693897973796) (lf 5570256915)) (node (lf 1098981675520901284) (lf 1117024657037197336) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 51132995510293) (lf 105014500835336) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 738667307118723080) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944730714125) (lf 900827140072210486) (lf 9002920932959310135346) (lf 15944730714125)) (node (lf 68723839311931) (lf 864793387331960876) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139091) (lf 1004400583371014164) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 972885277557686280) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 9002893890470824935436) (lf 4630585349)) (node (lf 1368227) (lf 7379562399781945344016) (lf 990910672257384536) (lf 1368227)) (node (lf 40136939708425) (lf 9150512902146787754038) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 945860936517435434) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 7969939277134040809492) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 927841584031383576) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 9298239987019668127816) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 972885277557686335) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981044251920580612) (lf 734172510832263184) (lf 6789167522324991524902) (lf 10182981044251920580612)) (node (lf 135801968418967) (lf 7379535384781250838556) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 122609640030216) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315284664) (lf 846758097832804360) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736230924) (lf 109964249628744) (lf 9002893914660080746552) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 963880277192015916) (lf 12953559197) (lf 12953559197)) (node (lf 51133398294557) (lf 990896931314827284) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 1098997064119549960) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 1098955282677825548) (lf 1543577607)) (node (lf 12282355879) (lf 963849490866470928) (lf 12282355879) (lf 12282355879)) (node (lf 118760746303684) (lf 1116994970222952506) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960523) (lf 945860937054306354) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723147) (lf 3375457) (lf 6789167521225479897124) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 1116998268757737496) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 925713) (lf 1135026961187029068) (lf 925713) (lf 925713)) (node (lf 68727597867093) (lf 108864469794886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 10939367448) (lf 8117540261217354580006) (lf 14429642899)) (node (lf 1515703) (lf 8855337961075482624028) (lf 1515703) (lf 1515703)) (node (lf 5973401625) (lf 860280996711710732) (lf 5973401625) (lf 5973401625)) (node (lf 16846315739) (lf 990882084149297160) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 119857706909780) (lf 7453367414664683094076) (lf 121508719730829)) (node (lf 11806492703664705601592) (lf 138546787287084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138553297944732) (lf 882810541331480612) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 6936714439023520940044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 6936741465019331723284) (lf 9740205138888510980100)) (node (lf 32438613270539) (lf 9298140877041540218896) (lf 32438613270539) (lf 32438613270539)) (node (lf 99740291233316286277107722) (lf 927847081589702720) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980517093) (lf 909832140437930040) (lf 16980517093) (lf 16980517093))) (node (node (lf 1140973577) (lf 3285391) (lf 7231952429390097743908) (lf 1140973577)) (node (lf 12685041813) (lf 138546787221528) (lf 12685041813) (lf 12685041813)) (node (lf 48933972369477) (lf 1135043453861691476) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 122609640210514) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 102259078152236) (lf 9002893906963499352106) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1134992876326518812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16644776150) (lf 972882532268441612) (lf 16644776150) (lf 16644776150)) (node (lf 16980599005) (lf 891813885987192840) (lf 16980599005) (lf 16980599005))) (node (node (lf 1826977) (lf 702640709660016656) (lf 9002983988851651575868) (lf 1826977)) (node (lf 97926681115943860034904130) (lf 864786791604420654) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 6567806579146423091212) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8117333081340843999244) (lf 155653)) (node (lf 1237135) (lf 7600761199080276983824) (lf 891820485338775620) (lf 1237135)) (node (lf 125907571875973) (lf 9150485876150976970798) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 860290894061338662) (lf 1876131) (lf 1876131))) (node (node (lf 1812045835) (lf 3522875) (lf 9002812830075578630164) (lf 1812045835)) (node (lf 90067113590792198824411146) (lf 85767007469592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398212802) (lf 1116998268757835840) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913350884) (lf 1004421476508172344) (lf 16913350884) (lf 16913350884))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 828752498369429540) (lf 10035172900632860393480)) (node (lf 12685090981) (lf 1117005965339246616) (lf 12685090981) (lf 12685090981)) (node (lf 51132995624981) (lf 122609103093823) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 118760074444888) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957988797898440714) (lf 10939433004) (lf 8117540263416377835562) (lf 85232590957988797898440714)) (node (lf 138001394393259) (lf 837765192095219756) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278219) (lf 122604942589964) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549853) (lf 1098979471933243400) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335431) (lf 3408159) (lf 7231970430594467725324) (lf 1335431)) (node (lf 532513) (lf 1116971880478507024) (lf 945866979402203210) (lf 532513)) (node (lf 118210990497927) (lf 9298023804341949300790) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 1098983323579875366) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3211591) (lf 846758100785922068) (lf 13624369291)) (node (lf 1433647) (lf 136347495268376) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 7896134315027861192776) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 990896933999181884) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3506557) (lf 8117477209723059650596) (lf 14161191059)) (node (lf 1499191) (lf 85767007600668) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 105015708942344) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 882782497342062600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477261) (lf 102265520750650) (lf 7305757431078695960632) (lf 33537319477261)) (node (lf 68723839311917) (lf 1116994970222805036) (lf 68723839311917) (lf 68723839311917)) (node (lf 138003407855771) (lf 1004406080929234964) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 990900775847247880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 909804097522712588) (lf 4630683653)) (node (lf 1315106069726666786) (lf 9150449830861283524624) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5973286981) (lf 864793388137316410) (lf 5973286981) (lf 5973286981)) (node (lf 16577781959) (lf 105014769811498) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3293523) (lf 972858890352525332) (lf 86321394720901)) (node (lf 1974447) (lf 102259682131992) (lf 1974447) (lf 1974447)) (node (lf 5302198289) (lf 1080977167783411788) (lf 5302198289) (lf 5302198289)) (node (lf 16846332147) (lf 122608700686404) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 878307490117713936) (lf 7969822193439333613606) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9297996768450533867548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 122610311200776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 972858889278226440) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 1080973874818842696) (lf 9002902921859335503928) (lf 121506572230797)) (node (lf 1564735) (lf 5637767212) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1099000914557960212) (lf 8389369933) (lf 8389369933)) (node (lf 8657969217) (lf 6789068428839538032652) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 7748371182666264117268) (lf 4764917767)) (node (lf 127005875364007) (lf 927820693713305616) (lf 127005875364007) (lf 127005875364007)) (node (lf 14497161412) (lf 9298140900131284402234) (lf 14497161412) (lf 14497161412)) (node (lf 13355992209000575352874) (lf 105015306682418) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 9731956871) (lf 3514795) (lf 765702103586127908) (lf 9731956871)) (node (lf 12282388627) (lf 963880277192015896) (lf 12282388627) (lf 12282388627)) (node (lf 50033618214931) (lf 1080977167783460942) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 972888583004946506) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13745439023113) (lf 138549404860440) (lf 7748461266753439596586) (lf 13745439023113)) (node (lf 16711688377) (lf 981870486714155036) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 1004403881369075724) (lf 8120901717) (lf 8120901717)) (node (lf 9298289549712696230074) (lf 990883183660941320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414155484147122316) (lf 702640708586242064) (lf 891816087292264508) (lf 8117414155484147122316)) (node (lf 12953526433) (lf 1117024657037197356) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 1004413778584485924) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 7969732107153134878732) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 6936777489418304241676) (lf 155655)) (node (lf 1826959) (lf 9150287701274697891856) (lf 8117513256112264724548) (lf 1826959)) (node (lf 125357547602052) (lf 8043744282121173909550) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892515) (lf 891817740720455718) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3408193) (lf 7453313349478921994260) (lf 5033287691)) (node (lf 129205167055019) (lf 1080949679992307736) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 981890277923520576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 122607895380024) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3342709) (lf 8117414159328276348964) (lf 1204243)) (node (lf 16443187365) (lf 131948912214040) (lf 16443187365) (lf 16443187365)) (node (lf 51133264076869) (lf 122604941836296) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 120959097700444) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 136347495456812) (lf 1098971775352242218) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 864791188308672556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398212635) (lf 860277698713649172) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 945859281344233480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3522847) (lf 846753702739410956) (lf 1597579)) (node (lf 105563922071696) (lf 819734302119346192) (lf 1098989367538286666) (lf 105563922071696)) (node (lf 7896134315035445444742) (lf 9150485880549023481910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876133) (lf 1004403883382341674) (lf 1876133) (lf 1876133))) (node (node (lf 42332338626571) (lf 3162443) (lf 8117450179329202356244) (lf 42332338626571)) (node (lf 11142328850567594852390) (lf 864786790262095896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920480632667160590) (lf 1080973869248577608) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8657969257) (lf 1099000917242314812) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161240211) (lf 3441023) (lf 9002956954059747770404) (lf 14161240211)) (node (lf 65424633258023) (lf 1116978477548273692) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713788950) (lf 107764957872136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775554745) (lf 76972793364488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569877) (lf 105564055633984) (lf 9002857885863061717048) (lf 51131384569877)) (node (lf 11658900736126696767532) (lf 105558753935404) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 9224371956933029609626) (lf 1004411578487455764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 972888576092618760) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 945832894541742092) (lf 13221601413)) (node (lf 1351813) (lf 900799095949033488) (lf 1351813) (lf 1351813)) (node (lf 48933166948361) (lf 9298023806540972556346) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 860290894866645042) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 85771571798154) (lf 3490135) (lf 1098959680724336660) (lf 85771571798154)) (node (lf 1974417) (lf 1135009369000722456) (lf 1974417) (lf 1974417)) (node (lf 630857) (lf 119852807913548) (lf 630857) (lf 630857)) (node (lf 16577880243) (lf 1004413780866187334) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 981874338628845584) (lf 7748515307749944885286) (lf 5838675991)) (node (lf 66524816023607) (lf 8043645193033766928412) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 134155384815624) (lf 1777753) (lf 1777753)) (node (lf 8255266907) (lf 765702099425329160) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506840682645) (lf 10939433036) (lf 8117513249515194957880) (lf 121506840682645)) (node (lf 516143) (lf 136347495530540) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 1004396186398179364) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050817) (lf 8117234002149041668108) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 6789149498030877360148) (lf 11208417415)) (node (lf 1515687) (lf 9150512881256066826256) (lf 1515687) (lf 1515687)) (node (lf 58829040082955) (lf 7600959383852160712768) (lf 58829040082955) (lf 58829040082955)) (node (lf 1925291) (lf 1099000916571226162) (lf 1925291) (lf 1925291))) (node (node (lf 11745222791) (lf 3309923) (lf 7305712384087305895972) (lf 11745222791)) (node (lf 133603213631667) (lf 1135017065582231576) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361344659) (lf 9298239990318203011150) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 122609103339594) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48929945329673) (lf 89620667269148) (lf 7231970447087142141994) (lf 48929945329673)) (node (lf 33539064487979) (lf 927827290783072284) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 1004410478438940684) (lf 8120901705) (lf 8120901705)) (node (lf 70926889558077) (lf 972870983906312200) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 221207) (lf 900799095143333904) (lf 909830485801779260) (lf 221207)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 1585337443753328672) (lf 1004421475165995044) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3211529) (lf 6272640659568023879692) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 7231952416195958210572) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 837748699420786704) (lf 972885278631592004) (lf 2214830097)) (node (lf 56630687883271) (lf 8855274924974350483510) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 945860936248999974) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3522881) (lf 828743702276407316) (lf 80396297311661228071944203)) (node (lf 1053937981793255562) (lf 100059182366744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 9298276011418640646208) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 1004410481660166204) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 3449251) (lf 7748515306650433257508) (lf 5570207763)) (node (lf 16443220117) (lf 1117010363385823256) (lf 16443220117) (lf 16443220117)) (node (lf 48933972254741) (lf 90164181630984) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 134153237332072) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 95668450983982) (lf 9002857882564526833714) (lf 14698111115)) (node (lf 1548349) (lf 1080963973643681836) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191374874) (lf 860280997248581652) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007727) (lf 1098981670956531720) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3260709) (lf 7969876222341210996748) (lf 872488965)) (node (lf 352291) (lf 837748700628860944) (lf 990907373722501202) (lf 352291)) (node (lf 1646665) (lf 1135007169977614390) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 891817740988891178) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3293515) (lf 7969903248337021779988) (lf 42334217707533)) (node (lf 11745452175) (lf 837769590141796376) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 9150548940839411433544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1004413780731969604) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 102265520676922) (lf 990882084955062308) (lf 15944596496389)) (node (lf 101717107957927) (lf 819740899189112860) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 111063492804616) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 765693303332175880) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280084) (lf 1080971125838446656) (lf 7969876246530466807864) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 109956263641132) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1004418175557320724) (lf 6241869901) (lf 6241869901)) (node (lf 9445859000902036996286) (lf 1098993765584617480) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 882795696851353733) (lf 3440943) (lf 9002983962463372509196) (lf 882795696851353733)) (node (lf 56628540203047) (lf 9298059812248247402512) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028745) (lf 9150485882748046737466) (lf 7047028745) (lf 7047028745)) (node (lf 13282196226605860044872) (lf 1004411580500721714) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3154255887) (lf 3490139) (lf 7453232293481722200100) (lf 3154255887)) (node (lf 32439284424723) (lf 963875879145439256) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583932433) (lf 1117010363385823308) (lf 7583932433) (lf 7583932433)) (node (lf 9224480056519836713138) (lf 1004421477447696454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 4496654360) (lf 7969903258232626429990) (lf 5838659591)) (node (lf 1405189058262908952) (lf 900805692481929244) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 48934106603545) (lf 1004392886252634124) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599019) (lf 882795691481792520) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 1080977171206242382) (lf 9002983986652628320312) (lf 103914386137229)) (node (lf 1564847) (lf 119852807913516) (lf 1564847) (lf 1564847)) (node (lf 16913244378) (lf 1004403882979688484) (lf 16913244378) (lf 16913244378)) (node (lf 1157563659344281792) (lf 6272631652368769122316) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 40133852274697) (lf 3211577) (lf 7748380189865518874644) (lf 40133852274697)) (node (lf 32438747504683) (lf 1134986279256752144) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607051) (lf 8855337980866691924032) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250155) (lf 1004410481391730744) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 3309929) (lf 801730900605157412) (lf 1187857)) (node (lf 12416606357) (lf 119852807847960) (lf 12416606357) (lf 12416606357)) (node (lf 1089990970752647314) (lf 1080983764853276756) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 990907379560972370) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054144109948558278664) (lf 100066497314860) (lf 8117414162626811232298) (lf 84628054144109948558278664)) (node (lf 67623924949035) (lf 981870486714220572) (lf 67623924949035) (lf 67623924949035)) (node (lf 136903762043081) (lf 1004413776973873164) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020102025499227422780) (lf 1098976173398310920) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319063) (lf 963849490866044944) (lf 9002956967253887303740) (lf 1319063)) (node (lf 1663171) (lf 837765193840148526) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 122606553202724) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 7969741114352389636108) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 7969822179145682452492) (lf 1335429)) (node (lf 4362346521) (lf 927820693310373904) (lf 1098986069003403332) (lf 4362346521)) (node (lf 118211393167559) (lf 864791189114060854) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 990896932522786854) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3260741) (lf 7453331363877431509012) (lf 13624254603)) (node (lf 24741897609229) (lf 5100634136) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 1080973869248512072) (lf 5167947789) (lf 5167947789)) (node (lf 16040943823) (lf 945860937725395004) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3219847) (lf 9002893903664964468772) (lf 5570453523)) (node (lf 1098981675520901268) (lf 819740897712635932) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 64327672045589) (lf 122606686879752) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 747674506507681800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025429) (lf 1080971125167358006) (lf 9002983983354093436978) (lf 33537051025429)) (node (lf 33539064438813) (lf 900822184887795756) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003542139083) (lf 828743699524943892) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 990899676335603720) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 891789699013197836) (lf 1409392645)) (node (lf 1400995) (lf 864770298393133072) (lf 9003002018643323879512) (lf 1400995)) (node (lf 7047028807) (lf 1116992771199762486) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 1004418177033715754) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 8117513229723985657876) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 100061195714584) (lf 131403384971407) (lf 131403384971407)) (node (lf 647245) (lf 9298276015816687157320) (lf 647245) (lf 647245)) (node (lf 8255332435) (lf 1004421477313478724) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046450943836164) (lf 89619861700624) (lf 6936741474914936373286) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 837755297698627612) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 118760074313736) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 882786895388639240) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86322065875085) (lf 927851487487967304) (lf 7748524324844804292664) (lf 86322065875085)) (node (lf 16980123837) (lf 1080973869248479276) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605853) (lf 1004423673115541524) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 120953259130888) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 6789140490831622602772) (lf 2617319431)) (node (lf 11745419399) (lf 981863889644388368) (lf 11745419399) (lf 11745419399)) (node (lf 118760746303684) (lf 1135009369000869946) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960491) (lf 1004418177570586674) (lf 7449960491) (lf 7449960491))) (node (node (lf 3154239495) (lf 3408225) (lf 6936741473815424745508) (lf 3154239495)) (node (lf 11289920815357227327522) (lf 1135012667535654936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12396716463577138528272) (lf 1117024657037197388) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 112434676557187077582389332) (lf 122608834904134) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 13086916632) (lf 6936777505910978658346) (lf 12282159239)) (node (lf 16711622839) (lf 9298059818845317169180) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 1004396184787566604) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315707) (lf 1098968476816801800) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 136347495596067) (lf 7969876248729490063420) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 1080981565829988396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297944732) (lf 1004410480049553444) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 7231862344203410636812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205143286557491204) (lf 3391803) (lf 7969759133148945661972) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 9150666003643397701648) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 105558754033728) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573144292) (lf 1004413779926663224) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 18143082815497) (lf 3375473) (lf 7305739405685070168100) (lf 18143082815497)) (node (lf 16443220147) (lf 113255335444504) (lf 16443220147) (lf 16443220147)) (node (lf 64327403610195) (lf 9150566962934502342742) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 1098993770618060882) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 105564055535660) (lf 8117459198623085019178) (lf 3959660571)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 136354006221000) (lf 1004421473555382284) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980598973) (lf 945857082320945160) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269911) (lf 6862891436130552741904) (lf 990895279094595644) (lf 1269911)) (node (lf 97926090784102505085681668) (lf 9150449847353957941294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 6936741460621285212172) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 765688909446594572) (lf 286725)) (node (lf 1564823) (lf 702640712344371216) (lf 7969903274725300846660) (lf 1564823)) (node (lf 125357748953282) (lf 95663149383726) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925351) (lf 1004406082137194534) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3277117) (lf 6936804515414115024916) (lf 2885787659)) (node (lf 90068884532267570048622626) (lf 927827290380009496) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 981897982089117834) (lf 1135012667535753280) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913400036) (lf 990896933730746424) (lf 16913400036) (lf 16913400036))) (node (node (lf 9731956877) (lf 3195253) (lf 9002839860469435924516) (lf 9731956877)) (node (lf 12685090965) (lf 1135020364117164056) (lf 12685090965) (lf 12685090965)) (node (lf 64327135158341) (lf 122609640030271) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 122610042863704) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 117658683621420) (lf 9002983978956046925866) (lf 10537361555)) (node (lf 138001260109995) (lf 864786790262095916) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626206978131) (lf 1098955282677489676) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980549821) (lf 882808885621522440) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597575) (lf 3440927) (lf 7453331359479384997900) (lf 1597575)) (node (lf 10805813393) (lf 1134986279256424464) (lf 8117540281008563880010) (lf 10805813393)) (node (lf 127008023109831) (lf 7600959378354602573878) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 1099000915765919782) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3227975) (lf 9002857866071852417044) (lf 13624500363)) (node (lf 25841409253391) (lf 138546786959384) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449731143) (lf 8855365006862502707272) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 1004423675799896124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 3359103) (lf 909817291662245924) (lf 12013723795)) (node (lf 31339772796967) (lf 85767544471580) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 122607894986760) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 891789696731021320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129505521677) (lf 927843788759089210) (lf 7748479288848530505784) (lf 51129505521677)) (node (lf 68723839311901) (lf 1135009369000722476) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675210) (lf 882810540257738772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 108858631045128) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 9002920912068589207564) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 9298023783451228373008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028805) (lf 864793388674187322) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 122606955855914) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 3342675) (lf 9002983966861419020308) (lf 702640716170477700)) (node (lf 16174669969) (lf 102260219002904) (lf 16174669969) (lf 16174669969)) (node (lf 925775) (lf 1117005965339246668) (lf 925775) (lf 925775)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910035) (lf 900827137522073616) (lf 8117414160427787976742) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 7379562406379015110684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 12818645000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 990873288056143880) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 1117002671837872200) (lf 7969903268128231079992) (lf 121508719730843)) (node (lf 532543) (lf 117653516156972) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 860278799299035172) (lf 6241755165) (lf 6241755165)) (node (lf 1056833) (lf 6936642381429482881036) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 7969732111551181389844) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7896134284241535614992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 122607492726834) (lf 1958123) (lf 1958123))) (node (node (lf 13892722831) (lf 3539297) (lf 6789203550022498926628) (lf 13892722831)) (node (lf 16308953267) (lf 981894675969933336) (lf 16308953267) (lf 16308953267)) (node (lf 102158438020456222141603906) (lf 1117005965339295822) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 1004421477716131914) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31337759301641) (lf 89620667007004) (lf 7969822195638356869162) (lf 31337759301641)) (node (lf 2039993) (lf 1080949679992700956) (lf 2039993) (lf 2039993)) (node (lf 5973385241) (lf 860290892316508172) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 828755793682972680) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 79167790186512) (lf 9002902924058358759484) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 1135039055815114796) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 761945) (lf 945860936114782244) (lf 761945) (lf 761945)) (node (lf 3318163) (lf 8117306059743079727116) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3375385) (lf 8117369110137863028748) (lf 548871)) (node (lf 8191210140627507527822) (lf 9297861653864642740240) (lf 945863680867319876) (lf 8191210140627507527822)) (node (lf 1630279) (lf 9150666020136072118318) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1004411579695415334) (lf 1990891) (lf 1990891))) (node (node (lf 2885902347) (lf 3440961) (lf 7748461254658811691028) (lf 2885902347)) (node (lf 129204361715851) (lf 1116978477548142616) (lf 129204361715851) (lf 129204361715851)) (node (lf 5167996997) (lf 1116998268757901376) (lf 5167996997) (lf 5167996997)) (node (lf 7449960527) (lf 1098983324787834936) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 3252619) (lf 846766896878944292) (lf 1543675923)) (node (lf 16443187349) (lf 136347495596056) (lf 16443187349) (lf 16443187349)) (node (lf 64327672078421) (lf 81368088477704) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 122610311299164) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 136352529055788) (lf 7969822200036403380274) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 900819985864507436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 1004392886789505044) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 972880879511109640) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335443) (lf 3178789) (lf 9002857861673805905932) (lf 1335443)) (node (lf 1335331) (lf 819734302656217104) (lf 8117540285406610391122) (lf 1335331)) (node (lf 8486430125394151096454) (lf 927841584031563830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 860290894329774122) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3195211) (lf 882786897804951572) (lf 24740957888523)) (node (lf 11142328850567594852366) (lf 900815587817930776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 1117002666804412488) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723048) (lf 891820491177246788) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161436819) (lf 3506559) (lf 8117540260117842952228) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1134992876326191132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713690646) (lf 122608700391432) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775325369) (lf 1098955282677071880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569869) (lf 927848738507571264) (lf 7305793459875714990136) (lf 51131384569869)) (node (lf 11658900734477227884572) (lf 1080969471201902636) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 9224371956382669815962) (lf 909832138022010900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1098989367538040840) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 9002956940865608237068) (lf 11074183301)) (node (lf 1876133) (lf 8043681215233716191248) (lf 1876133) (lf 1876133)) (node (lf 57729259970569) (lf 900822185156345914) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044900) (lf 882810542271004722) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 85771370446980) (lf 3539287) (lf 6272640672762163413028) (lf 85771370446980)) (node (lf 16174817425) (lf 900825483422728216) (lf 16174817425) (lf 16174817425)) (node (lf 5167980561) (lf 131948912214092) (lf 5167980561) (lf 5167980561)) (node (lf 16846315731) (lf 945864786217418822) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 1080953530431176720) (lf 7969876236634862157862) (lf 3691175955)) (node (lf 66524279136281) (lf 8855301932278463594524) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973401685) (lf 860268902083624972) (lf 5973401685) (lf 5973401685)) (node (lf 8255266875) (lf 801730896981164040) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914654638221) (lf 131952334995532) (lf 9002956965054864048184) (lf 103914654638221)) (node (lf 1581247) (lf 138546787221548) (lf 1581247) (lf 1581247)) (node (lf 68725718556701) (lf 860285396368900132) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 666609717644263436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 6936723450620822208532) (lf 13355901063)) (node (lf 1515685) (lf 963849490866536464) (lf 1515685) (lf 1515685)) (node (lf 58829979639883) (lf 900825484228100160) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 860290895269298232) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 3342691) (lf 7453286336677250744356) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 113254932774936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970954113218) (lf 981902372551442516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980582645) (lf 1099000918181838922) (lf 16980582645) (lf 16980582645))) (node (node (lf 48932092846101) (lf 89620667334684) (lf 7305757423382114566186) (lf 48932092846101)) (node (lf 33539064487963) (lf 7896134290838605381660) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 891817738975625228) (lf 5973286937) (lf 5973286937)) (node (lf 68727329235005) (lf 990885382684229640) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 79169937670160) (lf 9002920938456868274236) (lf 221199)) (node (lf 680003) (lf 819750795330633774) (lf 680003) (lf 680003)) (node (lf 843877) (lf 990896932388569124) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 6789149493632830849036) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 7305739392490930634764) (lf 1106053)) (node (lf 4362346525) (lf 864770297587662864) (lf 9002983993249698086980) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 9150422830154240180278) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3547567) (lf 9002839851673342902292) (lf 9597722763)) (node (lf 1053944578863022218) (lf 102258474057752) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 927851479636213832) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 891817742196850748) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422740499) (lf 3506553) (lf 7969876235535350530084) (lf 3422740499)) (node (lf 16443023509) (lf 1117012562409111576) (lf 16443023509) (lf 16443023509)) (node (lf 64327403610133) (lf 105014366601224) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440393833) (lf 134155384815720) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698373275) (lf 837769590745808950) (lf 9002893911361545863218) (lf 14698373275)) (node (lf 35738222026797) (lf 1116992771199516716) (lf 35738222026797) (lf 35738222026797)) (node (lf 12765696388745191309338) (lf 1004396185324437524) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093889000144529899582) (lf 891820483057057800) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8117450174931155845132) (lf 1409359877)) (node (lf 417827) (lf 9150422809263519252496) (lf 9003002015344788996178) (lf 417827)) (node (lf 4899528773) (lf 927841584434233398) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 909832139498405930) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674757) (lf 3342667) (lf 909808495569223700) (lf 42334217674757)) (node (lf 16040452267) (lf 900819985864507416) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 8855419050058031251528) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 945863686705791044) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 79167186206736) (lf 9003001990056021557284) (lf 46731190542357)) (node (lf 100617327796375) (lf 9150404801462079504412) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 122609103093768) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 801722100888010760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280076) (lf 1135012670153392192) (lf 8117450199120411656248) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 927851479636181036) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 972882532805312532) (lf 8389369947) (lf 8389369947)) (node (lf 8658067577) (lf 990910671452045320) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3457327) (lf 990868890815528972) (lf 1105927)) (node (lf 10847144907794593103878) (lf 927820693310636048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 9298059835337991585850) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 909832140035276850) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5301739535) (lf 3539291) (lf 7969741127546529169444) (lf 5301739535)) (node (lf 63225878470707) (lf 981890277923356696) (lf 63225878470707) (lf 63225878470707)) (node (lf 925769) (lf 1080983764853276748) (lf 925769) (lf 925769)) (node (lf 2007157) (lf 990900782491205702) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 13086588952) (lf 8117477210822571278374) (lf 5838921751)) (node (lf 1405189058732695576) (lf 7600959364060951412764) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 5973401673) (lf 860278797688422412) (lf 5973401673) (lf 5973401673)) (node (lf 16980599003) (lf 909817289648668680) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 117660831105108) (lf 990893080071340088) (lf 121506572181645)) (node (lf 1581121) (lf 131948912214060) (lf 1581121) (lf 1581121)) (node (lf 14832844956) (lf 860290893927120932) (lf 14832844956) (lf 14832844956)) (node (lf 3162371) (lf 6567779557548658819084) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9739988966106397196292) (lf 3277113) (lf 9002758786880050085908) (lf 9739988966106397196292)) (node (lf 25841543503883) (lf 9150548910053085855760) (lf 25841543503883) (lf 25841543503883)) (node (lf 99739700883462732043010058) (lf 9150485886046581620800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 891817741928415288) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 3342697) (lf 9002812838871671652388) (lf 9346855575561)) (node (lf 16443187379) (lf 131948912148504) (lf 16443187379) (lf 16443187379)) (node (lf 8929206034056095482002) (lf 1117012562409111636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 100060054863916) (lf 846770195413827626) (lf 84628054252200188107210772)) (node (lf 94902964506261946789871642) (lf 1080949679992766492) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354006221000) (lf 945860934504169484) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025498824769596) (lf 846777889042399240) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319055) (lf 1080943082922508304) (lf 8117540273311982485564) (lf 1319055)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1098983323445657636) (lf 942187) (lf 942187)) (node (lf 3457291) (lf 8117315066942334484492) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 8117396131735627300876) (lf 1597573)) (node (lf 270361) (lf 79170474704912) (lf 7969903275824812474438) (lf 270361)) (node (lf 127007486189767) (lf 7600923349557583544374) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3293509) (lf 7748479269057321205780) (lf 11476787339)) (node (lf 33538124898317) (lf 5637505048) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241755149) (lf 1117002666804346952) (lf 6241755149) (lf 6241755149)) (node (lf 16040943791) (lf 1004418178241675324) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3375485) (lf 8117459195324550135844) (lf 10134659219)) (node (lf 1098979476094877844) (lf 837755296490553372) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327135043605) (lf 105014769303560) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 765688905285599240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237069837) (lf 1135007172595253302) (lf 9003001997752602951730) (lf 51129237069837)) (node (lf 68723570860077) (lf 102259682132012) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733373595) (lf 860288693830090772) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 107759119400968) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 9002902897670079692812) (lf 2483134469)) (node (lf 1466531) (lf 7600923328666862616592) (lf 1098999263142936668) (lf 1466531)) (node (lf 4899528713) (lf 1135007169977679926) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 972882534281707562) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 945837292588253204) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 1080963973643681816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583948877) (lf 113255335444556) (lf 7583948877) (lf 7583948877)) (node (lf 8255332403) (lf 990899682979577924) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312403) (lf 783715955024183312) (lf 9002776811174164250662) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 837755298235498524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 122610042732552) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 891794094777597960) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103914386186389) (lf 109962102210632) (lf 7969885253729721565240) (lf 103914386186389)) (node (lf 139101174472861) (lf 1117002666804314156) (lf 139101174472861) (lf 139101174472861)) (node (lf 6241820749) (lf 105013293416468) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 1098999263142838280) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 6936714443421567451156) (lf 4764803079)) (node (lf 15503581351) (lf 1080943082922934288) (lf 15503581351) (lf 15503581351)) (node (lf 13490503876) (lf 8043708259921224646714) (lf 13490503876) (lf 13490503876)) (node (lf 8255266891) (lf 972882534818578482) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 3440993) (lf 7231889378995314442276) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 109956263641112) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 1135043453861691468) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 1098987173548294214) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 117658683621400) (lf 9002812842170206535722) (lf 14429642887)) (node (lf 12953526455) (lf 927827290380402716) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 860285394758287372) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250203) (lf 828753594659684360) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 136352529055828) (lf 8117450201319434911804) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 1117010363385823276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16913244316) (lf 891817740586237988) (lf 16913244316) (lf 16913244316)) (node (lf 3227907) (lf 7305649320498383061004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205143287027277830) (lf 3440955) (lf 9002776801278559600660) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 819740897712504856) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 963875879145537600) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573144292) (lf 945860937456959544) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1140957193) (lf 3457393) (lf 7453313358275015016484) (lf 1140957193)) (node (lf 12013838485) (lf 963883575726948376) (lf 12013838485) (lf 12013838485)) (node (lf 48933972369429) (lf 122605479125012) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 1099000918718709842) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 105557613084716) (lf 9002902914162754109482) (lf 6107144219)) (node (lf 103916399648923) (lf 9150666010240467468316) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354006221000) (lf 990896930777956364) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050869) (lf 972878680487821320) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269903) (lf 7084252365015470014480) (lf 9003002003250161090620) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 9298023799943902789678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1004400584578973734) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7231889365801174908940) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p34779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ec28f920aa0eb1d5c2e9878c89e70fdc2795071a0e241d428f914ca0e3142c2839070a6770e8c2e1931ca673085c1cc933782fa06d299ac50b24194cce28f850b241d20863df85650b864c9c10c88e7036a225c410531d844a4c72998c75907194cbe2f18576a65b4854862851b24754cae34b86950c314ca646f8913922a244a993c2190b8617b2992d325264e06b40d78f18a64f3d1c0d48f2aa64b3cec79181ab1f214c8e1598292a64342c490b84ff24214566865921b0a1248da7cec3e9008a04ec7ce840089e71b4c2794b43a6222d445a183971659454683b91590a124542279c12f09e54c7e56d8acb072e2a9298ec7c70bda4b141ef5311a6222ec41cc8ba4a6370134206438f87a20e3a98cc05308194c5e09284f4a62b178c2bd53138bc2178c27746438c8e190c3da42df846e0b7a988c39d0746312a647cb7918c20e646474be397be13845f1530f87ee0494279530d8eb20e3a985d30b1f6613fc7db530b8a2214147d853098f9a0f9a983c3f709e54c1631d805f0ca64c0e03e930191ea1fce46c87f2a4ab1ebc3d6925487230f441c852ff87a21d641c852fd8cee029c14b52fb8c3e194a142c235010e0a1234fc6a30d3e18621fec3e907f94be611a808705154bde5248b5501622ed297ad2f5242a110c90152f5889e10ec91052f3a5e605cc0b68fc4a5e740740b58fcaa5e3113c30f8400a413127c24e849324114ae611a80930515227e46c889ea4830454021850b253e4a6409d480b91b2202a7cec8a1101b222440648e39f663efc2838f9c91b7236c28e85051f69236e7d9850b1f7d206e3e38399042e060c1e488db11ba238c494892311ca21ec40d8893257206d492082d302620d2418e52ef8aca17b2976c7bb07b94bae42e8804a5d31d543e487b4a5cf0fcc2f285e30865217648d885ca5cb039c08552e3825e13da197c3cb065d4b863f6889aa5bf153c2ad8af0a5830f1c96052dd80760ffa96dc3f300d603c421952d9813a121a96bc18d0312121a96ac5e30d0e00c40c3820ea5a7136c2638a5690a324a442852d183f2082c08552cf91ba4b36491881a8eab1d543a9861881a319bc35340cd819a006406852cb813a122225cc5e501e212e2964c09d09154b1e3358680a58b224c961c8e511c54b0611283e0a57f01249428030a5731d440c18378a5630f443b086950f69079e2f083d10ec61ed20f2c1e503e6079a953c51f022604f2124c62104914756926918f80f6228e41887ed923a1fb23ecd1d3049e09c431587d88fcf06642c187670bb91f667bf824f220208c4958861b04923dfc8da844f0c524ac495391c707da475430d88370fce227c1ff8401092e125428f87d9203a474484880710092075c8c781428fb33dfc12791012562186c95987d911454ace118882f0491228e7bf91bf00be46d422792b1254e471c1f688a3094a49ba3a1c7590f691cfe3a1879b0e7d4ac601d8039257246d2953d2a707d24ac2953d2a7256318ac8da52a983ae033a953d2a71efe18a48ea844f2552227c3f388370c5a186c88092ad84620922954c61b0c0617fc20085190a0e4ac424552a79efe18a48ea861b0052027480e80350c5646d41f4844f255a4a9c20092b325524742956cf7f013a407401a80a722ce4ab430d889f0fce20dc316924d22014af607f80bea567128424a92b2a553180c300850725514aee3c583c2a31f043441b87e7113e20bc3ec88bf07d218a48ea861b024604948c791cb0d72141c27484010a424aea125c2310536092a95dc6030bfa10d421c8431237d4ae63199100a56f227c3f392b5906e4932959d1c7013a4072958d1d10b32472a3f1c7e312121b8a957c71102c20d0a956c29d0c5a4402955c82f24994aa68e5859909e922b6456891b1131091e0208235053a189c12352a787d24a8c848802900320fec1ff85190082474480e92a583ae050a951c623008a147c20152a18a16045409e529f8c4a092a2a3c71102c2151a94ec21903e217b4411892911b54a6e09e9299906a202647d880891a3165c0f888d11246209294bc14d0df605e439492959026239448b52938cda18640168296a5231d5c2d5528f8136031a946c6e10bea194a945c31305f24212944c76107194a0e003800525054a1e04d82b305294a16090811f041d49de42e891b120949ce31e92770ca620ee939883a89731a9425c440987e21022941c6b905bd4a062f284b8a4ff2104454c8d9115149f648d88aca4f70fc420652798fb2228a93bc007000218f412b5275914649ce48d88f0a4d70fc493548439236210a938c8a5115d230e3f188c280130024000926f8c761062936c2691fe123ce32987dd8fba23ca431c7e310c522963ee88a488170fc4205483d923a20f2935c62f081922d63f388b4a4d3246c41d526790c221164878844a4cb18f4329468782b6057c01846838d0e17fc341526382ba056401852618eae06342d543df878e0f7a92fc0b1020949762b385650a9e2c5292dc1f503fa078a92ccaf90ab6335292bc189031a122a92ac1c1039a083a929c23b004e182c133525183ee07fc0f1524f8a3214048e7524d8462091a176c23b0c120bb4133524b8f421e640c5838ea493136c524524789a62942922c4fb0a1a42f2921d243248a00d401c8fc2a48b490c798803f1e31490e01b803d00863c6a920c22507b9) (ReplayFast.packedGroup 6 0x327a9f0d3e114fa134453053e189a6136c66e53df83fe0ad41c853dd82ae1bfc0f8886f065d4f6e02e8258a7b3056419f52a78b82087c95353d782c21522953c5670bda4a9c3b953d590e21e5a9e9c18b03c14f4637f832ea79f16b40ff9280a79b20443fc528b80ba18f494553cb8fba17ea9e4c0bf278f1ffc45048478fca211a9e2c65327871f7444d53c1844e4b929dfd25102154ef60269348a73f0f449cf53bba54e17b29dcc811111e0f829dbd2cd036d4ed61668682a767232c46f53b1884212ea9d7c41d08b54eb61ef81b72757207c44952d5a70a1002366c6cd0e25052606292d4828f05240a382df10c61f829d4c187031200c29d3c14b02f14e9683a81e127471b1c98753a183164bfa384c7090f694e7e3ae838f273b1b343da539b8d260aba9ccc653272f1f7441853958ec20e429b9c3a726e54e4e0be874906f54e463368292a71f1dd447c888ca71b09d41bd538b91d2232c2975389809a10229c3d2ad270b20e445053838ec616ba9c0c13702ed4dfe2ef85aca6fb1bfc0ab852e81930124064537ba59a20929bcc1830ea20dea9b3c85110f64d9c15753778306165a9bac62b080d4d969b283dea6e71eec1ef5371831a16b29b7c64908614db60ff810aa5db23f4428887b25da0aba9b5c21726d31f141ef53678f2a0dea9b2c80311254d8e4268890a6471f1c1ef5321813a033a982c7570b594bc63c783de9207225448152ef9026224a976c1ef06f54b762f68775254f23e446e529f91f21dd294bc09f2527029c940528b8fca209a943c1f111d549be34c84baa4bf188c9a95241883a15228eac7b9126317242f6492f8c464aca40dc5b9103524b62219304925700e48ea49298ac24a5a493d14d2641248e3df92ee924308f4949491d842a497a48dc03b25e1245611d9322881b0fd4206490f878e4bb2484c231248124061f492dc91ff0fac93748e580864a7a125c62504950926118824891b3011495348d586224a2a44bc23d250d0b6e11b82da848708c412143e1878e0f82157c3cd055d0a1e11a8286851708d41454289846a0a2223ec3ed08f9105e1f5841688370fac20d433187960cc212cc23304b1095e119825685630f34158447987da11e2199c3cb06650ab61e682ac848b08c412242e1846e0b8216ec23705b90f761e383dc87b70f1c1ed43d9878e0f621ffc3e907fd0fee1f483fa88070fa420144e987de13a220cc3eb0831139e1f784e6902f225c40b4095912e025244ac8971129221644b888490e3225c438485b912e216a427c897109d205644b881483e323940f8481f91ca207a45cc8e51171222647288d490072394401481391ca204a00ac889002920e644488388fff22243ff47f591121fd2433c88910cd1f9646c87e48ffb23643fe48c591b223123f4c9010fd123ee48088fe90af240442b484d92022132465c915119523e6491892090fb248c43e484b9246212a416c92910591fde49487f6919324a4464487b925221ea434c92910d123be47d8908910f23ec443487791f621da458c90f11611fee48787fa9177247445d4875923a21d2415c91b1055061648d81848faf246c3eb48bf923622fa3cbc9310f2d23b6495879691d724bc3cb48e9925a1e5a416c9270f2d199647c86648bf723ac2fd482b91d217ea414c8ef0bf5209e47685fa83e320ac0f84823905207c240bc82d03e11fe641381f08fef208c0f84185902e061204ac7f901291fa63fb8094802b1fa400a47e58fca00523f0c7e100291f7e3ef80148fb71f6c00a47d78fae00529b0c05124f50dde1e4837686f30f241bc437b87920dea23bc3ed08ed11ee1f6847a89d70fbc27552458a2a491215ac23d05694d261f89348a68b17849a2533d844a4cf2998c3d126614a462f09290a6130f3c984531b87e24c6a98cc3f126314c361e8930ca62f0fdc98b52c18f8e4b0295cc66325714b5e1fa92d6a5b30fd496c52e38da64b8a964c3f525914a8e1f492a2a5970fd4965528987a24a22930c5d324c10afe1ea82be852308f41484295847a0a52149c23d0525169e2f085a6880f0fc4203448d87ea1232243c3f5090d12161fa8484896f179425b44b58bca12d225dc5e509750d061e98340868b0f4c1a2434787a60d1a277c3f709dd0e4e1e88392871b0f441c6438b87a20e2a133c23b04cd0a5e11e829689ef0fdc27b44f187ee13c2218c3f30861152e2f1854a8a93178c2a4433f87a60cfa1a1c3d306850bbe11f82ee853308f414c443387e610ca217c3f3085d10ae1f9842a885b0fcc216448987ea1222245c3f5091513d61fb84f48a87178c2a145458bc615121f3c3cf07cd16be2f085ae8b5717842d545a98bc216a22d6c5e10b59495e1fa9256a6870fcc9a1531387ee4c4a97ec23d25f9151e2f18546a55f0f4c957535f80a249aa975c2df25d604f29aec17726b7237c408c9151021209641281f0a6b3170498e5357808a10029aac86f119b2394466486b922a21aa9a9c6e126a310049a7c89f121545460898f9ca0e341c48a842b5856a027c14a534d9016242a9a5c6470e754d26315840ca68f19e433d8618a68b0654948534380e219242195341847e1d643a982eea67f03b4074803088030fa4200533d8f8e17b2969c4d125a54b3e3e385670b8604dc99392cf267145368a684fd0a2e144c854514da29a142c28390aaa29b)) (q (ReplayFast.packedGroup 6 0xfac02f87e4a867355c5568e051566371c710862102a609f4021924d106e202ca2e83d1079e50cc25084971c3a38443c5866b07861a140cc8629027a147c71254339566371c710862102a609f4021924d106e1ff45568e0528a637ec1e883cf113e4a8ca1a8e2503321e1c1e14c4b83325152556c15304fa04c40fc8201079e0e545568d5703ba06a45904adb87a20f54336934900320a62556caad1bfa054c56d4aad95662ab471282f704e12ff6317931a955b0e545598dc71c4218840a9827d0086493441a88ef106e202c09883d1079e1b5ca28832128b63854950850b0dc6264e1d08b9a84fb3644a32830705ea3814a198dfc84f720d447786de82d30f4c1ea83cf17da0d3c55641539c420f443d087af07aa0f3c64994531c0a37ec0a98d91060e0c547008e250e761c7c625827517f9054ea2e8ab31b8e010ca298dfb19263814710862104620f141ea83cf1a364ab4417885d28ca0c241788e251bfa514417082df06e60dd413d827504fa264c1b3882b0fae2ab45fe86370c7201640a981690e364a1aa32cab304e1517e0cc83d1079e06b4a2f54638f0e38140d687851c39518636386f4a8bf0f0c70254518d7251446fe545d822a044c70a8dfd28b70f441e99459825e1b4c17754578cd619f2a2ac767078551461e883d30d6a1adc177812f1c29499e1e78bac8007000c002828b24ce0b82a19cc9307a20f3c5cd94532865324e5598dc705365152611cc93069e308a42dc85b0f2d2b6e1e883cf1736512ca194ab395b6512c6fd826f1c020f443d083d30f5e0f3c7108ab31b220c5c17f83111c4a1cec6fe8e050e3e0db460b8c4b06964c7a559cadb289637ec1378e0107a20f4c1e7945115660c041898dfd1c0a0db468d816b156a2a5c1a683a5263e1bbc5664ab39c422b6ca258dfb04de38041e887a10f5e0f54712873b0e3e346c0b58ab3154a09d4565545195b6512c6fd826f1c020f441ea83cf1a3605ac5608aad04ea2a62a25c3d107aa512a56dc26f1c021e843d783cf28ae0c441898d911c4a5144710873b0e3e346c0b58adaa8a338846ab94570622364401e83131c4a0be46fe826f1c02187438f94510a2e147c70c8e0900a618cc20584591a3638340b5892ca8af355c1378e0107a207e410083d3079e3814a2c9457062e36440ee81a9163a2c7c590834d07362d0c3778b2ea8af38147128d5728b209bc70087a10f5e388439d871f28ae2a92a2cc29f28a9515e1e983cf172f2ec41a58b96a8ab37eca29c3d107aa4e42a28c6b90226514416f886510ba202c482813b06a21b82a28c34d0696513e09d934d0dc150d604380c090671fec419540fa86a4ab29aad355281d513621a80ff0101512e04d8290a89304ec94c8248a88f14842988e0d288b110c31d805f0835510e0219441827650fe94c92aca87b10e431d92faa8770f541e782d0a87314c498754378f421ebc39d54358dc223bc41a543386da37eaa18c6b90dc150be3639316a81b1584a06542d87921d24416542b90d2222a525d42b09b6131c525542b94a21324653539d8da24e72a14c7490ee9509e0218242a84b1f5c402813aa847112c97d542180721894a0fc07d283b228c956541b80ba00ec03e92e107f9506637d814d043e05dc40788c9282f14bca0ac40f08bd504e0cb87630b55038e07180e5006150460be874906f1503e37f8157066150360a686fb0a59502e16986d70641502643888e6a80f498c01882e506854afe04d823d257d501626b84c316e5500e2638b5aa7f70d3c0a586fd06614fce9f98b0f0ac62baa65ad3fb196950060d681af1f954fee2b793faa7ff05842a54a918b6e2a429fec21f02f132d69fe8cb50ae22b929fec5590ab62baa9fdc56d0aae2c529fcc6fb0e4d04b62b89258825304b4094820e96fb17142e385b516f94fde9fb85c50b922a129fbcafb0b8e2a429fac56f0ace32ba9f9c56d0aca2b8a9f8c5c50b8e16fc5bd4a6d89a612f453653b181de1a649d853ef83160e429f6c5c10ace4c729f5c7c30e8e16dc3ba4c0f84b60afa514cc0f14524fa626884c7198d28a65148ceb99d612f466e4a7da7d229f42648ceaa7d3136c2638a6ca7a31a9407884baa743055c9e84c0f94524e84607537783964a12607cc0f14524f049bb532386f6319c1ef4751844a060e13a83970ea2060c99193e186f6319e43e888c981f303c51493a118ce29e49efc09b10994e8616193e098cf28a4633937785a24d8e11483bf06c64c22949d3c507fd319e05582c919ba316c6048c8510922f32607ca2927c2089c97280ab01860b0c164884d14f213446498be5181e319c112839704ea4c8c9b182a2909b19b414a48498d1a0e5c13a82a3109221344288891055e07ac9b44a29859a28a253cc3b9274128de112932294534fa45148a6d097a2982514c2cb27d229141628699044a28a451287cb0cf229849498293146e09d41cb932311262234444884b054602ac24f849307824f7c53c875126ed4fa616582c50f96088c26984c90cf21ac46048cc7190a2f3406a929318b60a4c13a93e7072e02ac991888b10a221ec157879506f6060c66c83c127bf174c3ab85e524c238bc83a81e524a21ed4363930f0a7a12ea949c7590772062c97f93df25260a529f3c275072e0a8c424884d10a22244157879107bd4f9625e84d3099a292a9f1c4d109ae) (q (ReplayFast.packedGroup 6 0x523e01d8d16882f371c6ef8df3087223d444f94891b1a23c420b8df708d718a4a4644179b8e377c21c863b07d2105c48d8d16882f49e41f485071bce516c0928dcf046e1ae4415841707fe00cc02092a51aa5105e6e38ddf07a60f54a4782670c124c3c98b85210b32105c2358de2a91f196402b80210832128c23584891bc552363c286f52917183c3425489808a1004a43c5090a3e146c6f38df71bde1b1c332c62906df1e1437a409586ce0252141c8ef0dc1025638a8dc71bbe37cc3d087af1ba61cec3748d17087218ec1f4803b00be24b4a1e816b11e223d46c6927910ba1fcc44f8303062a106420d807b07fe373c6eb80d70a4208dc9878de70d82047441582e10fae1a3c14184730e9e0dbc05680950cc9454628f9150a8f7011ca3d92aca90b017c03e54839a961c7c69254819b8e34c2a3fc04302d6507aa3ec71f04da39caa3dc8310fba50f2a3cd2d5255951de02f816b00f951d60b58d16a8e351c47579473888634b2a38cdc70872113c698546f81360a62a36c6070c6a4b2c2518418a8d7021c05f54698fba1942a33c82910724932a32c8a128c720e4124545d91fe01eca28c4cb0ca1512603d865101ea1aa41685447807220bc124542787a20f549ccc677014e0a629c3c8cd11d535ce3158d729c1b3834274525980720922702d3970ca104b6702812d15e5382600b840a9ae735cc0a98e0924b1499e405813ca4b3351c6e38d3104161ecc25d83d107a60f5498c927b1a2e005c00c8033009a099c1248d0b0c0e20bc244829924fa34d468f84a501123b4e33184789d972be4712ced31865388600d927a9c0b14842ac92589ae7054c6e387b304160f4c1ea84bb1ae649ec00b801904ce181c2444d7382a6371c10587b3097638842908e090f520f4410083d307aa4c6493d80170032006c0198051009a099c96886070c120a6417793071ae616bc7028ecb1d9e03fc52c84e114b938867108e0902a6371c10387a907a21ecc105820107a61ebc1ea931924f6101c00b8019003600cc028804d04ce12ec96886070c12122414c82ef1ae638942a5857509ea16b4136831f06321e2437a4ed386960d3c6424ecb81fe129452b4e2581fe296a710c1531b8e38847828ed3088618ec02f841b115620e498c927b1bd600cc1244e219c121ebc0a98dc7040e1524579816d02e63884665856b06ce3352710c7a10f5e1d046cf8cd526be346a704ce0902a5387631093990491386631292ac94ef29dc2ad89f89c2b03840f849e993d20d344f54e1182265122706c8c5106d38266e383d10f66082c1e983d509764c6493d80170032006c0198051009a099c3038609053212241778d73092638166d78ecb1c6e34d46f18e5707d608d414e808700be044c6fd94269ae7360c6a78d6f1abe35cc6858d531ab60fac11b811300be024c1248dfb8fca20da6e3c3d307aa3646324807104cd346e68d8d911e121c7c7824d918e4a1c8478a4d1b9d063a2c38e8e8e9927010c0b59448956719ac964415382a636445598e0900a249ec559862b1c112ace68d8e1d09362acc6e380470c4e346c70e81531b22383428c8e25062a38146498dfa9c1b2acc6e380470c4e38069c384029aaf20e49564d1b9566371ca338e011c12189c023924d106e227c68d8e011c12054c6c8849d091e355c708804903ae4c82700c1531b2237f602893489bf7493441b889f1a3751ac1ff4aad82e601f213ec8370ffa03020a9c27d02a6389428f8e090c562ab256dc59925912ab613e81531c4a147c7048aad106e1fcc28b8e191566371c021931b1aae346c203843508b2383402f80ff00f5054e13e945d1566371c0218adb02a6387455688371016170c09c415395b651745598dc70086054c556882f106e217440581391bf618a4a32830905ee1cd47028dfd07320b8435a94630de937eea2e8adb1566371c0218aad106e202c09c827d0f421ebc70c851509fe382470a8bfd0c5e1b1c6ab81a91c0a0c243c487410de92b6e56d8e1902da346a56dce211c021cd45598dc7061238146499427105e49e468d885d05ee37f413e945d24ce385436082e10a120db47048adb1bf5499ea23857a9c0338040b58d1a84fb5174556882f10ba20d44778ab31b8e010c41b880b027a04ec933945104fa3892a28c153042e514437186e1074e1eec1a88e0507ba380444782f110d637f49fd82de84fb09f470e86290f0a51a468d546b888e3882a34cab31b8e010ca2e8aad106e202c09d813d105e21740a9816b02da380470c830905ee1cd47028dfd0dea0e6435a82e0a8cf2acc6e383d1079e324ca298e051bf60a746ab945f8f1650ce0ed83c284fb2acc6e3804304fa389431292ad04fa3894a288ab31b8e1894a2e8043106e20d440588ef286509f6a2e8ab31b8e010c68d8aad106e202c09e813b035a05ac13e4aad9566371c0218aad24cf2acc6e386211c412ab655992ad1b8d09f670283091c01054e5568e0502a63894184946482a7499c70e8ab31b8e3884310815304fa010c926883511de20dc405945d28a21474a19c13d0dc61d9ca2f5267a866499c9de8e08a4cf519c712815304fa147c9335467955a3814a19945583b60f441e7944d8f120f0aa19d4331c1218ac6ab8ab31b8e3884310815304fa010c92688370fe651741188adb1bf6101c0438d1b289a05b470c84591c1a) (ReplayFast.packedGroup 6 0x4547548d291a72113c7ce4ef98dae1e843d7873b263e3be46df8d470a1204540b584491f394c7e1e883cf0e3e4c7c69c8db31a221adc283803b089e4d4a69cc71f008a147c0b58d390d6e111c9a94ef58dae0f443d087af079e0bfc17c82f31b4e3a4c7398ec30e7634b438f816b263d3a5e74b861d0c463b0a74bc08d1112187c78a861f060237ca444cddb06023b1a046c24106de222477a8e9728b636fc77c94c50a12045402392ad29860232a62d45b1df2142408a80471e2a0bdc74592ad298720dc405813b02d6351aa60c01b0052032aa5fc0210195520e08694829253006c01480ce922f0174224815291133a5c761408da55a1adc285811507de002411983c5105e20dc41a88bf101623bc27484eb254204ec37086e30ac21bec0a687470b7a05fc10987b70e5224a448b805d111207c43eb808d0b2d01de02e816b00ed3bd674b8ef51d8509fe12a827f10553bd60238ef5297b355c4864ef5a912180430786b50606516c77a8d771b12141ca5dc6e30ece1a1277ad48902460c0ca2d8ef51e2a1ad4a5cc6e3296f1d9ca45c601291551be1e883d528dd3bd602494b70092141c28c92a51de952de77e8501254a3c42a32c05d00f93a5ea2d8e97008e5194181948902461ad4307860105ea0bec1248835106223bc3ee94b70092002431e87a90f42111c32886a90286075c3c6867ca96f35dc6c48d63296b141ca56c71f0dc1519674b824128b652b46d994650a0e370c17b94b3801252c61288270a8cb011c1f48d1128ca246aa57c0472893092441b889f289152b674b8047049220dc44f94ad0a3e5122a56c04700120924a2d94ad1dfa0bdc73f8d3900ba113ca3f54ad906e227c2849449888e100274bcd6b2892092412280431b4e512c17d8e96a89334b441887dd106e1fcc004863d07aa0f3c02e803908aa5122a55c58508f552a622383fea8bb1154a2e549f80be527aa53c07b26021942a52cd6b053a38c2a51c7250ca552862528478a93f129420c549d82de04eaa4dd49b007600d46b5549b9a5a010468554998c761942938d27108f1517602f863b28b9525e3639306a92b0d2c5095493a55a4e169c283fea91f011ca474c1b98360d3c63b5483822a0f441e9945b05de1b2477e5481822604546e7945b1bcd51ce9708400a8e3021c0448e31284e3aca0a9c03b08024b8403d400982a609a40044edf8226367a76bc03b1142226c3fa87dd00fa0d3c97d4eaf8fea01f26e3c34f06a22e326b9c6070d0900266b9800906df0dbc310861f1bb50dbe76186271be500266b9815300120dbc7618eaf1b8d3b3e43587f89d5f09b40a94dc79d16011c6e38edb0f421ebc956882f106e210c44f8d4700be10eca3f840107fe36fc757873b0c521bbc18183151cca3aa4a2986851c8a19ac1b6829b25723baa757c3d1079e126c786846b1e2a141c77c945b06361e2c73bc1d907850dbe0a98d730012371c3d087af06de1c541b3873b0dde39dc7579473292939de02392ad28f620c43ee9481089e3b7c32b4dab8c0e19f220bc44f25f50dbe0a98d7300120dbc20b83e9008e4ab44178837106249e444f87dd28e2113c480891b0a3e1464283826d0dae371c1e983d51cee18d431d82671b563b5c76780170046516c18d81d9028539de22792fb0ca21c7c73b805f292551c6a388008a8fb1aa434054718dae371c698947b04da520a20bcd73082e20c43ee81531b8e35cc757863b28e251cc3295471a8fa054a1b7c1531ae6371ca38836ea92b054c6e38d731d5e18ec20b88310fba194476fc6a90d05105e20b92ac86df054c6b9800906de23dc41c92ad048a011c0218ec71b4e514c18a8e979c620a6c749436f82a635cc6e3836f1d5e18ec32881531ae6002476386290d52394c37587850f0e3a4c3408dc71d5e0fac11887a907a208041e983d50c0e19ac33682671d6616b471880570046024c14d84f505de34b41228eb71c9e00e4417811d0fad394e31486f51c6b183c33e4417807234b21b7c1531ae600246e38047255a20dc41a889f110e10041ff84171dbe514c71a836f1b560c0c18a846b1ca63a5c76b836d053617342e583ae86df18a4284851b1d9e3b5c363836e882f18ec20b8650a92712fc20c52538bfa181c340441782a635cc004863b008e4ab441b889f07fe1fcc4179279082e494aa44c3d107a64a5609182eea4a7352c235849b1a85105e02f807b0996106204ad29502ed00266e38ddb1be6377c1f48439012a002420b92791132494c6fb846b1bde345c48d85bf1201494e6e392531bbd105e6ed80951be6371c6ef8439082e3634022948911421fd4a4a5253a4a6524aa4acd8d1b8e377c68b948502d6524e1368dd2882f376c04a8df30012371c6ef84171bde524c6e9846b24a637daa49cdc71bbe376c6f984390c760c3c68b8df700be106c29094931bd61184289871d195d524e22f857c882f371c6ef8439291e105c6fb85190802227447792531ba60bd41838dcf1bae1ae4a48c76f0dc5494e38f943c882f523c6e38ddf087218ec92988a10fea345c02f945c8013371c6ef8df3087223c447a9279113e52246c684171bde494c6fb851908020fec0208009092a354c2518de328db19ac96552539b8e377c1e983d524a608ec314948f08020ffc28084950942379c6f18d530d8e0494335809d00921864018805728d9)))) (q (q (ReplayFast.packedGroup 6 0x369c727832108da044c021800904660f441e983d5289638c414d836d159625ec5c58b851d66094c0498847257111b66d383d103f20804a2587851c623afc0f0829b06da06b458f41a382da01f20b4c0470c4e0c6419092ad106e227c0b48d99034611b4284851b0a2a396c73087e91cbd11b6200846d0c5252346cc81f9040239840f081ad164d11b639a8e5f089639920d1c29b108905a60238627255a20bc42186d708da068c5fa829b02d12fd60b4836d257236bc1e88acb173e1e1424d8dba959718a4143c66b0d09068e0238627255a20d4443882f10ba210c004811317ea0a6c1b682db05c217dc35a828705160a9c047862906ce1bd41a48767075e04dc0d18aca97eb512c28a851b0a1238ec7208e3f0fd318a436387850e6a1bd2236c627008e318c63292ad02260fa40048233078a0f4c1ea83cf105e20dc405889f027a04ec2008403034606740d68bf5073230845fd832b05ae0954129882b0fae11b406c87e910452fd6004823307a20f141e983d5079e304c5fa8c470656094c3eb80d906ce31842b987c12539319608983490c4e011c00483d107a60f3c14d836d249a304c6238837065a202c44f813d027610041b381a318c215cc48c4c6387a2512c6ca829b06da2e82462c837113e100a422d44b1c5105a6a258d94811702346ed8d5302d2022c422486198ca16e45a248459b9e39fc6c68ef91ba60c3c6fb8ef50c4601246eb87a907a21e841b68845021a21840a181d70f1a318a430c3d1079e1dbc6f781d7167e0e9c623484586da1ae4170886510c221744628845120a379a77ac0491de9379e37187670ede37bc0eb8efd2572378c55985830b3213ac6f34e7f9bae374c6e781f9040204c41908e7f03320784022811324ce37ac28a813d100a202442e889d2896372c1b682e10be2111420052678e6a1e1493352a985c2219c4145267808a044ca2586291b961bd41b686b50d8e0b846f388650a12499a73fcdd71cfe146c9548dee92331f043938919112a0f82565c00907a20f141e7832b03e2224c5608acb25771f041f052a987a2512c6e5836d25522c7c09b8a96a5531e1477e4e7f9bae0f441e7944b1b960db473f8b3f0746311a77ec3d1079e3bf45a283a516713bf61e883cf07460ea46264e7f87a22e82140c3a7174d022e0468ddb02d2374c6e78d5305020f441e78307061236346fb8113008a1ae473f890b101604f40cc808b078539fe311804507a20f3c3718767078606640ed813d1bde202444e849b0805022e6fb86b90c460114089839507d2354c00483c50ece1b8ca258905121624346e5885d1016227c16f82e1027a04ec201814b06e6084c03087f71032126c0db40618466022c030801485030c1c1848d8d0a3e37da0b4cd5305023bf40b483d1079e4aa46c6851b1cfd4aa61e883cf03aa0f0a77ec1691b9e002419383d107a60f3c6eb944b1b960db46088c19157b0e945c5416982d2373c004832706922af46eb8dcf07a20f4c18d86ef182e0db477c4abd9dfa379c1e092a9062a2af2954c349063e4a96024812502853bf628385011bee1e246f74ef58a0e14646f38def024a4a9274bc5ff0c1e1bd255ec3491b1a147c28d8df71bde2af43c48318957b0d241e883cf28660c620b4c7151b9e05a455e94871b192af61a48dcf07a20f3c55e8df70a3237bc0eb92bb06352af600483270c522af46f38501291a37ba55ec6292896372c1e883d30d8e1bd43c38dd7099f0db455a42819b9e00241938d53050217c431184cf1bed28be2c284ea82d3512c6e58009064e0f441e983cf06a205a460882751719133ea258dcb07a20f3c267836d1bae1e1c1e1831503323634089804525d5133e1e883d318250a066e78009064e354c1e883d3079e0a046c684cf1842304c1a88c3d145e0c543778dd7073630fa517cdcf00120c9c02483491bee0c6c35c86e103aa24140a1885d021a0b7a267c009064e0f4c55e42819b9e00241938113008a4aa4a3a813b1f3a202444e840307a6133c517408d87a20f4ca2d808d1d2e0a046ed8d531bce3bd46fb83030d920bf46c682ef2906142400d80291dfa031c954c00901ea245c68b4efd8c52363402281f9040206640f0813d0f0a202444e84030d0a19ac2478de29df3512c6e54ef5811a516c1408de70d6e3a5c6a98ddb0a0e3bd4a448d8d07a20f4c177801b021a00a40228efd1566160c27588c7101a3be277ecde70a0e378c77e889d091e4a8a77ec04510123be609e8199019d3bd6a2d8de70a0e1adc1f4860f28de372c77c94b70dc6241445f84eb0b064b246f186631de93be6a2d94811b1a183c6f385070d6e0fa4a5c8905009251bc6e587a904023bd43318de3013a2acc95485aa9deb0024119882b0c7a37ca73fd4331bdd222631e8ec285030c0417f8e97011a516c14088891b863bf478a94830a120bcc7478d4b1c6f111c0b58f9c85033bd417f8e97050238dc1378d629c6f0be40fc82011ace07741a486d707a21e843d783cf1b0634e639d871f16850a06a2986d728b60f443d087af079e0bfc17c82f30502365471d8e2b1c5e011469c92a10e76391438f93109a73045435b851f100a202445f889d09d64a8c2c18ab3091e38da140cd391b3e39fc022851f0d6e04541f4800904663a2c692863d1236017444c92690fae20ac14082569a733be46d18e9d0a3e) (ReplayFast.packedGroup 6 0x1f9c4028807117e1fec27484eb0b22124c06080bd06460c8414f80f902020d241698f4d27ba19b414b82e3186123060298155003200cc31581a11a823d5c3c58e7f1e9a198c2ea80531eae022428586b7022a160c4604e4180a6055400c80330c5606846a08f570112142c35b8115033206a47a9878b1cfe17747a685830cc6230627588c11162124c23d4d418a161adc08a866b0916160c27588c7101a1f9c7208f528fcf06a495041a180a6055468c850b0c56006426f8f5b035606843f38d410916498424f8b609a833d6c26f8f570b0a126466689258eae169a3f3cf5b09be19a43358f570eeb169c3a3c585093233320d0cf5b09be127c34286690cd63d5c2d3819b8b0a33320aac50b0d6e04543158033046218943f3815525422014404880b117e20d448584eb11ca1b8c14e87670d0a19b43358f6f0b0a3daa0aac7e70c4a08c428586b7022a18ac203804d00a200cc00c83ef035206840cd81ab264a350472b8e7f1ede0a74043890911ca20bc41a88bf0fae23bc27484eb02aa1b8c37087470f6e15843ba8fb7124a11640f880631f4939fe33686849caf06ac31282310ece1b8c486883911ca0a747b7866d076e0a5a3f3c0330fcd386633686808fcf1f9c70c4e29856621323f3c6250a161adc08a87e69c0318ac203843500a600cc26f8f5d1f82188471484ff11b63eec22c8fa90c763804724882f106249f43ee8e571cb751f43284e578cb219b43358f711f5e021c24994a09c030a74700866d1ee138a67e080531eba18ac01980191c513926310924c9c53188408a8e290cda19ac7b88faf053a124c5e24e299c5238ec7ca8bc5093e3efc720c78b0d0938ee0d4929b249938a6150829d1c021a147ca8f711f7e0a5c0d5849f07722d82706c66b0911380615086850f163e526f7c57115e11f9e4178837106a22fc40588ef09d64a843f386e29bcf0d9c2c04dcf8baa06342ef4dbb8baa177c6d9c18d0b5d36be2c087050af1368e3e092869b3318f402e82569b2b1adc08e8e0d24b135fe0cc85dc9aef518c4634d6f8c76110c02f84189a9f18ec221949e98cb18f49ed4c638c76110c3294c61901a04ea625c71127fd3086232842a903b00fc01c8f248be30474170881d2499000e00185f1048a20bc421885d1841000e16e800310c620d4121446d88da357a609c81d255911b623683151acd11b6187846d008e189c926882f108621746098d5b284e49a400487a90f4208043d78d63064e312c16f85f50d6a1b0412c8d7700ce4c5c6b785ad28721d043324c4b8012003412c863d1b05304e004836d1826308616e82db0bee00441454c13861e0c9c6b14bff91de0b8446c83a10dc517463138047255915ce1e883cf28bd05a6045808d02d215cc7278da70086044c2e88bff105e0dbc9564bff801249a442e82df0bea096402e8d2c97df189435c92ad05be207642e882e8ba3022c2e8808d1c9e00241938e731ad60f441e783091d8e1474a2f8ebe8ba3023472781131ad6002440e83271ce6174435c8bee8ba317445f7c3091d8d174602186250ba12076a258bef1c6115ce0b4808b011a002402386270ae6357c6a7811317fe20746b14bff97fe147c6094bff97fe304e1848d8897ff02346af81130c4e011c35c85d18ba24ab25fac32717dd211e3fb888a903b0c9c956882f24d2217416f85f504b20174685457387a20f3c2b988471b32146c28f8e61103a39aa423c573108e2fd45ff851b1b7d2ffe2b9884717ea36fc786851f28aa3c525fac0090c7a304c5ff8dbb03b62fd46cf8c210612370a610c627008e0fa400482330d72141c9568db3105e20ac32c866315b636ba5fac0090c7a189c0238327255a20bc934885d04b2003416f86b917e92ffe28c8bff1b85304e28d851f17ea076c7888bff861252ca5fac3d1079e0f0c3c38bf497f7085c9d64bf5879e0f441e1878b1e21211ea2583d1079e365428d851f1c82392440ec1db289915ce31380470ae65124a258e448ba30f441e78837106a202c477813d18961b8a2b9c57317ea39922b9c627008e51244238bfb072a3c54313804700124ab435c8113105e20dc41a885d1016227c47782df05c2236409d840108061b8c3708327065a0dcc10985730ba21edc0db8729122620725fdcdbf17eb189ca574847908e2fd46cc800917de0c9c1848d9e97eb189c023800907a20f3c5fa811317de0c9c1848787078606640ed813d1d0e202424a889d08052fbe1e883d307aa304c5f7827517252fd6313804707a20f3c3c383c303b6398424a8e00908f20a472b8daf0226189c02383d1079e1e1c1e18199108b50fc09e48298f0e2b2a12ac11d04a91fa6313804724990a6695b840284ab1b042754169811602340b48e931ace368c02386271c9a044c956882f106e227c694944b1c5e0fa4004823300ba1f5c0498e9b0cd60954224840084ab142428d8e9d15b63a920b4c08b011a05a46b58d5f1a9e011c313811308da49344178837106a20c441c885d1016221c3ee83190642095417085f50d6a0a6438a87351af6508c6c142998c52199437a8d7f0ece06b41d742558226095409e85090a3614546bb8d7f0fd235ea12ac36d1ab6044c1f483d307aa0f3c0d683a1073235fc3c28c2517fe0b5c004823307a20f5412a825310521f5c32c8083053111b614d94531ab505a6045808d02d2)) (q (ReplayFast.packedGroup 6 0x4c5417a873a95ff147c2838aff1b814a6e18b8df4a4cf1f8c44e4d738bfa35ca7e0c5e1277a31842ea85d71d8a1d9c0cc86230dc64d3446c4fbf8bc23eee3c285d49f530c9c7334fa581fe12945344f71815607ec10185e1026206ac0ef85850a0a2dd279bc49708053aae2f0879f0f5a3c1c39c855919ed3a762eb8e9d03b931862f185e10a3e142c7628efb16334d2400d84f0962f3cd46e04b0b98c22282583c5e10bca029c33b848c960303fc25289f095ff3cd477d4469889a352209dc4690ece04ec2f085d495fb17842f28487090a00642ff927a951712f42638af6950f2bbc2688b0281bf036c06f87d688d317842f28469160212f457a44699dea3bb42348aff0bca3cd454584e11df511a62f085e51dea3bb45438b19160e11a457d4a879b823bd4776813b0bc217943c2878b1e2e2a1c9de8ec50a3e2c2c545caf108d22bf2543ceab1b8207ec10185e10bca36140ee81a9150a2a2c2348a86827704ec78785e10b6e3ea209dcf0f0bc204ec7b88b189523178c2f08f368533011c14c4a898942100a09dca911e1e1e9c3cf81fb040604ec3c6830f03c22a2209dc76705e21e1c18383051cce3c5c6e08df502261ae428e8625008604ec564d34d0dc52a4678787a70f3e1eb42f08a910e762b243c683c11f4a2c5c2dc8a8e9f4b3a343cf87ad15221cec78b8721262a3c1a56bc343068a0b9c131861895933c3c7d28f0f0bc23eea548cf0f0bc22b245448a910b72172458c4a898bc6178437786eb262615ec77d8f0709f22c2c2dc8a8895933c3c3d3879f0bc607ec10185e11f7e3aac1f381e303c20c0c79a838f1df62b24377857b15663c1c77684f90b0a2c2a564c5e11f4a2b5c564839b16313efe2f083c11f4a3eee58c8fa98b822c2a7d2c5b71ee316cc5884b1381c24e6a57fc5e30bca2bfc58984c9059a27d2589c5e30bca2bfc2638b129e63011c7984f6f8bc6179467084c914dd33062f185e51982296c25e8a669983178c2f284c909a6330279fc7fb0fdd3cc61378df49d3715b472dcf0708aa34fa72bcd850c3e396c72b8d7d1e7e3dc474d8f6f080222843fa8d850bc617946868fa526863cc46b84fa59a1a356402e857100f93a6e72b8d7d1e7e3dc474d8d849ee313ec79a8d789edf00ec6864125824a13da74dc3e91d3623d444f891b1a193cfe6c28e571aa2011472d861f1afa1454200889b0fba3a6c6a880451cb6187c6be8515080222844068f3f0ae204ea79fc5e30bc2043408a81131af2358436984f69e6b178c2f08f489caf361472b8d691cb6187c3cf87ad1e6a011c0228d551aa23cfc18b8f5d8e764c5279acd851cb6187c7ae8f6f1e6a10027b7cd850c3e1e7c3d68f6f1aa24c5438a873b1d360c5c47b8d571aa93dbe28f85091b1635e47b5c6c726253d7672b8d691cb6187c2f18f3f1aaa4ab441887dd1e823a6a7abc1dd0bad3d2609284f09e8b178c9a98f418e2a15ea79fc30b061a0bcc6a88d8b1ac2011428f8bff8d72044c20088991142227442e880d17fd3cde1fb92e29df31e2c0ec85d89caf395c72d8ef90c3e0ffc79ac89b0fba3a6c799c71526293cc644d87dd11421fd444c927928b93bf66b893431ab13be602380451aaa0c446a84e579dea395c74e8d809deb17842f28ea58cd6121274ec5e10f16175274dc61f0bc61794a1e8d712686356431e86531cb7113c6864e57892a12846ba47778f721dda0bcc6fb029a1f041a883e1111e2044465891302f214bc22187289c831d8c0cb83909c771afc3a482e09c0301c49b74d418b821b6c49193290e4d34561db930c96af5014a018b5695232a445454d0f8f9e1d023a1c7cb0e8529de9e18650918f112c30f94a2900f07cc9b647758ae229da348c36b052d163e03382568b07022424c94aa88fb17dc275427d854238ea0aac7fd25690406028810102aa3d2a0d0c4e9001a106a0aac05300a23cc43158407086a00cc0aa84fd0a063d147a384591e7e3d2431d827d1e6a068479d82a10c4a493441887dd0cda396a13ec05109fa3d1422c8f3f1e9218ec35b80531e621894118803307de0a74a338051006610d40298f3109fa3d147a484591e7e18ec2818f470c56006432c86631e82122425186850f163cec125882f106249e43ee841900ce3ccc31286530e3e09b479c41558d6e014c0288f310c5600cc00b827d1e6a0a740aa847d178a014431586850f16127c7a3447d810e0a7432c86070cd219ac7a087471e8e1e2c23e858f17b511f67a086b70c4a08c42c192ab07de49f445f882b08fa139c25184110a4210cc79f458f872a1adc31282311a1e0fbc5ea858f249a20bc41a8843105623bc14486e10d221edc37c929f11d91d1e26f85b10ee9055602980511e623cd414e862500663cec125882f106a210c47786e30ece1a1432c866b25f23d041d0815484fb014c0288f310c4a18ac019801909be19b413e8f410916160c3a388c71072201c79d88c185424932403c66d0342504c14b47478cda1adc12a8f370e8e3cec1be82968e8f19b4312874684fb19b435b805300a23cc4312862b006609f479d87478542493441a88ef297509f623384df1cfe1df40d085a70e8e3d1a0aac08900a601447988033092605520d0c78b1cfd055631282a104fa4932080c62b00a601440198019022a380435b850b02aa34540d08d411eae022472088c11ea6) (q (ReplayFast.packedGroup 6 0xfb420884788827125c02080610c3e3dac77b808907da178c2f085e509c2332c6668cbf1396100c27184e508de2264208c7d71056015c209841089c31d1c24b8f6b1dee178c2f08bc909c22f1a3a3c3171be20a741508e431d4e18a458b44718d7a02247b587a70932276430f80410e8e11c422383ff11421ffc31485c301820c5c6f4829d054238f474f8b178f0e39fa238c499015611c23a3c5010e8d276624c8f6b01561e9c0fd82030bc23ae42c287470b82170c66d89d916c9299e336867e8d7b3dac0558ee31dd23ad4250850108e307ec10185e1199a16dc2dc8cd313b22d8206fc62f00a2102c21a8f6b08e2234435e8f031dee037c78180ab041a178c0fd85670a9e042c6a280ff13e9037e04483ed0bc6179453380df1db1299e055820d0bc607ec2f085e52686387c0858d45046601747b7803501fe01ec53887eb09ca1f5a35ecf6b0d7a179c77949d98f0e078a35ec0ab0b0a235c27c86bd01fe34fa35ec0ab041a07ec08585c30d79235e2c288d3841a07ec2f085e519c613240858a7091a33b9c253c5e71dd111c6055862f00a2102c7b5820d0bc607ec2f28459021611c46828ee31dd234dc76688d101fe16242c385b314ca29bc2f485eb094e12a42928527250d11c6055820d03f6042c3178051081611647b585e511a63bdc6a284711db1234e055820d03f6042c3178051081611647b585e511a2161469d8ed101fe12942d98a6491a302ac0fd82030bc22344469831503c62ca2469c5e10b862f52468c0ab041a07ec08585e111a202c42e18a7091a302ac10681fb021617842f288d119c6132453848d1815608340fd810b040617842f286bd062a078c2648b708d7b07ec10185e11412078c2e0878714f5165e7b580ab041a07ec10185e11b7a36c40ef8db50b0a165c689810b01fe28222cbcdb11b7a3dac6da85850bc206bc6d285c30b921e1c67c45918c4211a601f924c882b161412a44118c6a4b9c76c413b843e1042048c5e100c71e142ed406181223c1c0308f6b1df604ec3cf87ad00c63c3c20a84f91b82121c187874080c711a40308063081a3b12274cf3f00f5121e2b885e30ab633c2206cbfd03f6080c2f0935f1ead024603080631d8a18bc7b58efb041a178c0fd85e50af211640488d491dba37040288bfd081a36140858eed08e303fc252828314c911a60308415062a370220ac13b01223c1c0b68d4881bf148c2528ce08123018409d85e30af6352439a816b1d19018e0308f6b1df6018c2808414810b4e14926406380c202140318045008e4a6c6e040858c4e37d4137806102763a3418b8dc102d63522031c0611ed63bec0318115023a37041818e6680c7299c2348401113211c476e80610bc6153445f8f6b1df60fbc2f085e500c6338c4ec8cef09d6037c20986bd0fae024404280611ed63bec2f085e319de149409d814d0bca338c10f8d090823205c25385e90f2d024609d85e10bc633bc0a685e519c6087c6848085102e239c99e84c9098e323453882cf19e902162f085e5010a02446c292d91dd9018e5338469080222642388edd00c23dac77d80630822164446944118bc615ec252813b043e22fc93c80611ed63bec1f78d091dda2c1c723823501be104427485f50836121c35e806511a1121e03085e30b6e1bbc679441187de138c208406394ce11a4200889908e23b74030854d1ed63bec1f785e10bca274c03187d70106165c2438eec8b2f01847b58efb0b0a10567df8f0e80c701847b58efb0bca178c670852509c604ec0a689d3043e0fbc6848063082a20ac32c8b17102e07c447388d70b2e161478785ed0f721e1467445978e9a34247768597160e17a4723865d11d52c5e2f085e50b2212147764aff80ce18fc20c447180c2178c09d857b0e6a3a3423482090f5a17949a18e23068a35240b5805d02a6370426483031f5230da208c5e10bca104c20887d71056020c2388659091a3bb2533cf070276178c2f0855b19de299c67985b70baa3c3a533c13b0ab6178c2b88cf10dde0182234c5e3086a11a42bc8f0680c3178c2f08f1700c2299c7628ef50c463bb424a84971e1e361457f85d70baa06640eb87671b8201145648efb07ee4b8c9898e670d6a3f02564c6b715924a82533c061277a361424988d39dea3bb2030c0611d8a4ef446947e191861f82469cd491b0a018476288d3041a07ec08580ff14b123662f185e109e24c4c011860925cd234e78b8dfd18c23702141c5e30bc2179453384e114d1018678b8aff00c20a0c7988e8c85070a0c78385958f3e1eb41a48f5c850701840238df5008a370478b862308d20fec44e88ef1e623a3439086e10d720bfc73340618276018438a93150ae23c1a030cf1700c21adc311840305062272030ceab1e2e188c201889d11de226442e88a1027634242f185e11df60fdc9718e67162e1ae4406862307d2236408986e30dc2084c0bf8e3b05c20b7c2de85950742052c46988d710d6221440b93fb00c24e4a755cf170c46100c44e88ef114220342f185e1253a3bec1fb92e31cce1ae47558f0f1e6a370446c85c90dc53aae78b889d11de228440686231d561d9c2f185e107ee4b8c7338f350bb237040cc88d89d573c5c2f185e107ee4b8c73386b90dba1c54677857b1d554a7678b86230806226445f86b709d604546e084e704aa399c3cf87ad1d56) (ReplayFast.packedGroup 6 0x49f424c8089015607ec10181df0a9a0194252847680cb04ec28c861d00822a2444e88ef113249e41f68cff0bc617842c2858b1b6a0fdc9718d9b046e1ae4a1887170e3620ac32d846f11d623340a885290a5a10e4032841882a3178c2f285b916dd04ee2f185e50c7a18ec6c993431b5904966e28dbd1b521464030879f0f5a17846dc87390e3a049467b40139b8a01843cf87ad002636e439c871d0a1e165c092c5b916f1036e2dc8b688027004c6da8585015608340fd85e101b6344c08584550249036e055820d03f617842f284591b5a344c0858fa480270fc404483ed0bc617849718d9b262613c411b8609021a008c9738d131b5a00d4252805f0fb622946b7401181be02ac10681fb0bc2179420880111e6a004c06d813b0506116408581511da234ec25280ff14ca16cc534415181be1044008801301b604ec14181510a06069a141c5e30af1069e055820d03f61164770810b1a9a068625280ff0505054606f84110022004c2c280ab11a504ee79a879f0f5a1ce42f385e11e163bcc28186bc81b7104406f801100263cd479980da824b03fc52740db8bc6178406d8f0b1dfe13e44ec40db8156018438e8ef30a06235a03cc0790e3e1c7474240799e161c947484013802601e47778f351dc6140c68280ab041a1e7c2f181fb0f5a17842f287390af211647668d37021603fc53289f314e229bc254814d0e9a1624292813a80f3178c253857b1dcd004e4688f351dc63bbc35b80610c3a140c1f7811b00a2054441388a90fe618ac68280ab041a178c0fd85e1081610d422c8d3702163b3401a80ff14de017c6b785270a4a12a403c8a710b12161c09d40118822037c03081251e6a004c1f4861f0082128400880db1dc63bbc28086b70806226408d882b02a308c411b8de505fe396208dc5e30bca18f431d8e1326863b3206dc4a10082018430f83e91e6a178c2f280890342341c77f81510a32113c48d80db1132228444d927924d249f43fa87ff0fba11ec23c80fd0b16046c76893431c2e18f402e8c6504ae506c32986510dfa1a340a5871b0b19046e31d805f0956046a0d0c4a1008214042c188ad0805054679a8d3a81ef1c54a1e40118822037c092801300c23cd42f980111dc63bfc044865b0cbe34ec79a80ff01ed046e20d865300fa1c5c38d9387281903de250851901b6010430f840311421ffc07e844f11361f7468380bd033e105c0a987170e36016c94340db889e187c02c80f6802317dc2f9841101be049400984a10082018430f85e30bca14042018899117e05446828eef1a6e113c06d825509ce13ac008800d023606842568e13268613a207bc0f702a503f62508041034e03f405e44e9815608340fd80ff0216117c52444ad889e226493484a10082319412b84e91dae03849ee41a18bc2179466140db889e341425080410c3e1404201889b0fba226493492790be6178c2f2874d0b12036c6b78ecd2686384c02e8c6504ae506c32981530ca21bf4346814b0e3603dc07e928681b7113c682868f0b121d3425080410c3e1404201889d11de22843ff8899117e49e42fb85b70dba1c5c38d88eb1172036c25685eb0a4e068206dc0db0ed117ae2f581f0902b20543cb41a18bee17cc0d04769894201042dc84c90179054620880df024a004c250804100c2187c2808403113222fc20a81511cda0bfc6fc88a11072010412441518bee037c208812500261404250804100c2187c2018899117e1614273889d11de1b8438f87150a9a178c2bf85e128322bd2009cf350a9a01842f18eb51d923ae430e86b70a061da438a871f1cea15fc3f0801302a20c2c6ee40138b0a0fb42c188b3116a230c413801309d51f862f185e50c7a18ec3b5ce0b26863ac20a8cd0100c21c5c38d803f0a061adc6bb865b0cbe23ac466858509ce13ac0a8941689d3069c07e84e901791da67648f351d72140c35b80610c3a34042a687e1120a377411887690be61b8447989068ed3140c2c286b70c3a0fb42c188b3116a23bc46188270dba139c27586370c7218ec3b4876b02a24e2a482c61d120a0bfc72849058a061adc20a88bf120a1b823f0cec91e6a3ae4281858500c21e7c3d684350b2e1cec3f08eb1088634ba3f0cf351d7202242f185e5268610b47058057046634bc01a87e105ea39423f0c3ed082a04743f041258822037c030879f0f5a1ce40928eb51d923af438e850f0b2e161479a8eb88b2f178467b458d8b1a162c94341258f5a037c3cf87390822018430f804113962a2444c9279024a165c38e8b291a7e017474d80ff02a52ca60308b171dce353c69f4b178bc6179470d93431da904960308f0b0896010430f89cb15123bbc45087f50f5a1e7c39c8597162e04943048b290ae252146a64b298bc617946108ee0962f3c2c2f185e11dfe27662c2855919dd272e28c850d1e151d1e2f185e51c4e4d0c77045978b2e3bbc785850d1e6a178477f86bd8b0a33da092c5e30bc204922cbc0410c3e178428c8a89113a23bc67b85b70dc9104606f841089cb178c21a857e8823104401a8d4488233c4c79a8ef70d6e018430e8ee90112165c6fe8ec10a0e125c2f185e10bca332c6668cbf0806139423784111131165e11882371be20bfc73144718bc6179431e863b0827387c9a18ed881bf01842cb80df0d7a11c42098ec089c31e1c7534411a4fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f438f8d71062e362c79a8d79009e139c61e832705fe3582273c50709fa35b46be8633058f116420540fd9aca018479a8d790f3e1eb439d8d8b0e3e0b1c29180fc858f3cd46bc85e319e213f407ed3151af9001e00880071dea03f46ba8ee909364ef475a40fd8922123c6c093bd1d81001e00885e1000e35445598db101fa0b1c2738dc500c21e9c3cf81fb04061eb417c82f303c236941c88da107ce34e2273c0611b8a18746cb8663046a0fb46de813b0f4e080c6cd83930d7217ec3ee84e71b4a0c146d0871f0ca6135c32744e78f4e1e7c0fd82030bc20e543b7836d03c21e3443042c78bc200446a88ab31b6203f46cb804b1b7a18b43d381fb04060c041898d9b072607846d2836d058e1a04303860f019e178c2f085e5004200a497384f71b5a36d4252858518bd0b1e0088d5104ab0b3406640fd809618b43d382030cda026c14b8255071e0c0407e42558cda026c14b884d076e0ed433f82c7251d03f633687a70f3e07ec10181e10f1a4a3c166867e800f18b43d3879f04060c44003866d05fe0c5c1c7878d05260b1433f4007800e149407e831104061e9c1c880610f3e1eb418b82ff06161cec3c693bd1aba35a46c58d6109d2359207ed3bd1b01001e18880610bc20fa430f84471cae03f45598007000a00ec18b82ff061609547748e4308e23a9c7898e630cc61ae41b692a884ab187c2938f3509ce14041fd8899117e095438f86b7145e39f2293cd4d0c3e14641fd889d113623bc3ee928c8a4b0c4410187a7072201843cf87ad1c663b0474a831705fe0c2c764873b0f1a394473a84e98ede0db438f8c6881fb0c4403085e101fa111c72b8899113a226c55988bf11de1f7418b82ff061613a42388e891e261c7c97d44e98c3e13a479a825509ce146438f86b70dc61dbc73842559dde3bfc73685850a020952274c61f25f650f42fa863d0e8e14649a944e5805200640a140c1853e06bc06044ada7864bea255c05d1255129e168826d057d004677a80108837129457f441190ba0b72206c44f120103f630f94a880cb113c76b401180ca00446fe8411083601846fe84a71e6a1e9c10187ad09561034188862d062e09bc17f80fd04d21b541c78899113a226c93488ef0fba12b47488e6d1c4e35341938c64895b1e7c3d6873b00c237f42538f35095a4c5403c44ad80c212b4272844f25f617d431e86e10a0e385a272cd2b053e3482256c0610f62178c3d685e50cda248414b86350c9600843298435085910362f08ef90956103479a8de900c237f42538dd9053e373425680fd1bf2227428386b711de1b8438a871d262a37b2256c66d0f4e080c3c28629060619fc1c782c5052510367df840c882f18f4328440d854212ac0308dfd094e3cd42f080fd081a3be4756440d913a23bc030840d060e226c3ee85e30bca12b4a1e8e992686381c31e84171a5512b638a871d262a3a8a206c0611bfa129c79a84ad1d3e103473844ad8bc23be2255cdfd1e6a178475a83ed011212ac6ee82a11df23a52255ceb904820bfc1348e51095a382c6978237023a219402e87e4894f18842554411802201946fe8061094e106c20884ab8c3e18746ee83171d91106e02080351a5d10460088065094e10446fe8f350956226442e84ad093a004403284a7095622843ff8fbf082216c403087a70f3e178c0fd82030f5a178420d831104de0e3c5e38bc9173e1cec1f384e5179a2eac2ac881b2679106e7df8dfd1e6a106a273ceff0e3e3a02272c0c1286a020c0448e390cda0a5a256ceb91bba394408e86c104de09a473a82df064e382a255cdfd1e6a178425584ad1f7603f2256c4931d6912ae2538dfd01560184106879f03f61eb4a548ddd062e09bc764873b1cea34bc085871f01fe2892253cf350bc23eec01f80610c4237f425392b701f9129e01f80610c4208c42088dfd1d6a3ae43f08e5107da022408e86c10b2220bc42e87d710560b8432c866306d638cc48a8e0b00ba34ba07ec4a701fa3b8c2838eee81fb01843cf85e30f5a125c07e83ff0e7212a621a8578894f1274201447b8c7a18ec23bcdc926863782208c303152237f4030841105fe106e2f28ddd1bf237a46f2861f0082141c04484971e6e2f4445087ff099202fa208c3031bfa0184310803f249a20d44778837113e2a443cf87ad05ea1cec20880fd1dc639f4777840d8d6e52d207ec497081a0ffc27280fc882318842f185e11d923ae473a86b70e3e2f8c370440d892e112c1ff41a7844a1f1c1f092c5267903f675e8ee71e163bcc2838f3680cb36c407e806482a307ec10185e11d3904962f0840d0f12175207ec493094a344c055820d03f6179407f810b14ad01966d880ab041a07ec6d680651b52344c31580fd08b236e408580ff092627bc2ad8cc081fb178c2f280df9c1210b2032c0111b62022403084970082187c00983ff11421ffc2f080650bb2066405e80ff1a250196009861f00820ffc44d87dd0276194c38a87851b8a1c7498a8db88027113c6894011815601842f181fb0406179406f80111b7a36c467f81df1b8a0fb404484990c3a004c6d480410a322a2444c88a1113649a493e87f50ffe1f74092854d0276019423d85f90cb6197c0a88dad2686364c689805d089e03f43eb92fb00fa09640a787170e3e1c6c40a817682a337146de8da90a3218740208a891132) (ReplayFast.packedGroup 6 0x11de2f184a888df1a3c069846f0ca610d422b932f162d11be2f28ce70bc233dc4ee868f01a623c447a882b113e11bc48d8e1315fa13da08dc5e30bca11da06fc0df0026046c79a83288bf320ac959411b87de037c08d80130d1e17e441b889f123637f427b45f9a4b21a3a27bc5e30bca1daa08dc0110bf2004c34785e30bca3cd419484f72686205440d811b1d61206e00885f900263cd419485e50bc613dc9a1935f102b1d1c28393bd1d6113de0098f350652383c27b874709fa141c58b8e0b1017116414144f7802217e43478bfd1c16046e22783fa81bf178c2f2880b162e046c27b83290a1614242828747102a4d0c70584590c5e037a40aceb1024a3b6227bc5e30bc23dac27893130e8e006c01186090a3e4b9c9a48eb08237046c4058b170d1e324c40a826d0cb5046e08a811309ee0ca4369811a902b383c1f9868f0072188495688310fba20d44778837113e178c649865b102a10d42bf87150e6a1d1c38d86e0902b034c2f184010ca6382c38a84590afd202e34780390c4205b43268e1102362a44194811528811f863108c93001a51fa326c51709fe19323edce05255913de2f185e1021a045427b83288f131e1c33f471b8bc6178435b86b906524b8c08d471780864ab236ec11509fe5272348c50b0dc111ee42e823710560b8432c869082774e5c956411b8bc6179436e40d38c7618f431a811b162e04ec3f0847b1c1e09b4069447b8bc6179422c842a827718ec31e813b08f6147c284864d8e2e1d1a23dc63b0c7a046c58b80d308f61d1c39a8487a62a2c5a23dc63b0c7a11ec227868e88f704ec022863b0c7a046c58b85ef0bea3d1209dc63b0c7a046c58b80d30bde001c009847b1e6a149c02383290e8e141ca3c85ef0bea1934a07411b890e18ec31e813b0e8e1c742a687ad0f3e1ce408d8b0e890f1eb42a6879f02761ce408d8486827718ec31e813b0e2f3dac194413b8236034c31d863d0bde0c34187847b0276010c08a944102da1a3a08dc63b0c7a1c5c3a38f6b02360ca427d87e08e2f18ec31e84fd0a2e1c5c194411b8c7618f47b5832909fe00445fe85f881a718ec31e80d3162e046c00885f90e360ca43c484fb09fa1f845fe87468f1318f431d865b01a62c5c39287ad0f3e1d042438b0e8ed3011c22594788e37046c38bcf3500251b7672a93431bfd046e069863b0c7a2c5c32d816f0f5a1e7c3a087250bc62c542a78b0e81a718f431d865b0bde178c0698a910d1e197c08d816b065204542bc87170fc21b74649830108f51b7622c84350c7a18ec34780370bde1b7423d8bfd255a35c441b80ff0fe6020238bc1150a1238da194c5e30bca385c9a18ed08237046c00940d38c7a18ec32d811b02760ca406980371a65034e31e863b0cb6046c09d868f02d6034c23d83290f4e1e7c10187ad262a1cec36e83130dde0e3c74c8b11153e0e7c56346dd8c763dac76885090fc21af60299348865318f42f786350bc617842f2934308564b9c6ff8d1d086a1164011811302d61f847ce850909e2385a069c11b027618f431d865b0bde18d42f185e5255a20dc3f980d3268634740b586bc81a718f431d865b0bde4ab441887dd106a21dc41b87f3101620bc42e811b027617d42f18d031caa044c17082df06521a3c0b58139262a15e40be8715086a195c1ab808128fe1f141cc821701a6211c1ef46bd8bc6179421592e7086a015c03e468f8bc6179469993431a39046e098852508f6178c32f8579086a046a32fc79f0bc61eb439d857a8cb7178c2f28e792686380a2fcc5e30bca3bf22f5d2690fd5165e17a80128b23011ca3c447b8bc6179423d43fb8026001c00880610bc23cd408d8de91aaa2acc9af8fbf1bca37746f8861f092a14041fd8899117e10541818dd08b1b026c14a45298cda225a293c735262911c63fa88aa8237004c030852702361c549af87e10c42194c47b8839255a00e4697411b8a4e1c5400880610bc2395c559811a8337140424a819a8237011c31092ad106e20c444f87dd07fe194c08d8fbf092a11c2293c0610c42004c79a80110bc2149c0238e57255a2acc41b889f07fe10047df85290a02162e2478ee88a4f149c009806126be188479a87e11d72382c1878e7506063944360811d064e0b7c42f8863107a20d412c80012559162601c805d283d161e9af80128a4f004c79a85870a4e4d7c75c45278bca178c9a185870a4e004c008858926be35b22c4d35f1cea4d7c75885e115663ad40308fbf1d8216142c493151d7916262f185e10e4a148c67e458780c218840098f35002217840238e57255a2acc41b889f07fe10047df85290a0213ec98a8f028a533bdc24a8ee28a4f0c3c009c06100223544293843500264e246d445278022354403080071b1e149c9de8da88a4f17845598db10c42011c247949281fb17842f292d8800f018400380fd0a4a149c5fe8da90026187c7b58db507de18c409d878506021a0c3428d9b0d52196411b86c127961942293c26f00c2149407e80070f3e1eb439d8dc51b421c7c02585e10a4e076c18e8a911b6a1adc2ea861d02761d9c36f93bd120e36a43ee801325f5149e3d3879f03f6080c2f085db019e1e2c04d8da507ce0e445a1452581fa001c274c5e103ae175a273c44108723af207ec0111aa209bc03082090f3e1eb46b28269068a356418b873b1b16)) (q (ReplayFast.packedGroup 6 0x4c41fd413381be00542208523081e178c009813308c632aa123d3bd0123005406f84e701220fea07bd2d91dcd02460488133002a037c273861f008a100444d87dd11421fd444c840f0bc6118407b82470ab632aa123d279008a187c00a80df28ba34fa07bc01501be103c230813309ce2b8a048c0911ed63ae2048c09101be005475e85230266139c2f18cab01be103c22d4091802a3af406f80070026377479a8eb90a46188475e80df09ce103c2f18d2f08c200e465585670aca24b200ac5e3002a12a41fd401581ee02441238ddd0c423dac75c8133022a010c00a8d6d04fa3a543c3846f08e7010c422446f8bc206640d585d91d810056048824701ee37740218f6b1d720454099862101be17845598eb51a5e3dac00a8eb884d720e438b40f788de09ac123813301be110c07b820d03f64ef40858473094a2bf46f287e104da39f2239c44301a617946b78a6524f203fc26d88f11aaa1884328446f81be09ac22183fa882b00e4956426b8b0e3dac69d862f24f60134686812515fa35147b88d36848f09a407b409184d6091c20a809101be10e430f8473000e04cc022811508ea1004450880d1a5611bc686447384d6105404880df08e6037c21c861f0266011408a84011142203441c92ad1bb211bc6aa426b848e0244189826b01be10e41fd84758076037c21c861f026651cca3b426b81be10e430f8d0d1a32004401e92ad02664b52123c4150122037c21c861f01a609ac02385271aca00440998115080209f4450889b1ce220e43ee82470ca238b435482c78c5219b43c4426b8122037c21c861f058e35540038133008a09aa163c0df002204cc163446f835204f2163c43901a6187c008803d058d10560488f6b01ee35e42378011007a037c21c861f0266100445087f5007a51dc69d409181be10e430f8f6b01ee024420a8133008a1004450883904d24ab46f4446f84da3a0220ac61f0bc6001c0098f3508de37a2048c47501be10e430f85e108e604cc02281150802226445088bf101a20e409e92ad03322acc048841488e710e41fd44159bca37c4239841505fa374223ac0df0872001c022861f026609ae200889b0fba034c13544739be206b46ec432999ca132453942c78802226c3ee826b9e66194a07bc0f7000e09ac70d80130022356479a8e17058e0ca47138507277a382a163c26b1c3603dc00980111ab2001c6e48f351c2e188406f84731c4e1adc9de8e0b08720b1c7a2447381ee001c1358e1b0653149c13840f78266037c1948e0b08720b1c30f840111361f741358e1b01ee4c521f5c58508fa160a194c3291c2e04cc09880df0bc2179457e8e13094a338c2c28e1f277a054200ac05f07d6034c2f185e10bca12944e98ce119c635bc27188ab114a005423a85fa865304cc1358e1b01be08242f187ad0bc217941fb84df25c60d1c7b5931309e2197c30780290692123470984a519c230dc37f815726aa14b2135c0df088209ac239813306523472239c5e30bca00440098d591e6a03f470b8e130a46129465242c7808a011c0038dc884d709ac06f840f0a9a116a135c26b277a3562135c26b002204c4055815084d7179c70f4133858e3dac135862101be178c09985150a1211bc7794133858e3dac13580430c4204cc06f8eb909fe3af49568f3310621f7431080d3087a194a163c26b008604cc06f80d30bc617842f284731d92142c75c84f12626043401486b50c1e123475a82c71a5d11ce135862101be178c28f85151e1611be7a0947a858f188411883eb00be4ab441792790fae20ac2398d6e84d704cc163826b1bba147c6fc426b88de11dc28f826b1c4d11de1358e0a88df11bc76485170cbe3af2237c51f0a2a197c78542c788de04cc06f8f6b1d7237a470b861f008a1454779826b1d020b1c69d446f8266037c28484ff1d7a103c2f1845f0af10b1e98a816b0e2a24b2099c62b01be178c2f09319058e4c6c58c81328343006c9a44133826634ec28581251a9904ce098924315fa08340fd81331aaa37940d08de88267017c22183eb0c4204cca0e94848267188411880d302da04cc956882f10621f5c3ee86530e2a4c5477380891af90b1e2378477090e0b1c2828de91a7600e4221805f09ee01f40b585271d0113de3f592791ade129457e8ee2858f11bc24380d31be235143108443058e1fac3fa927911ee35bc2638650858f149c1634487890e3c4c2858ef6890f14742828efe88ef178c2f085e51ed613c498980290c1e1234243851d1bf2353423b8eee890f37c46a28ee908ef129492c8d6f115220da237c46f1ed611dc78985171e0511de28e85111e1511be23785110a0a3bca237cef709fe3c0a163ce891a8a00dca3b41a18216068206fc0df02360b1c30f84f700a6186c93d42c7858e383c06f826902350ca60b68ae2858f037c08d80070d1e178c2f288d906520fbc23787470c620b1c243801700a610b427b843508ed121e06f811b000e11bc3a38631058e236419483ef0d1e49ec27b844f08ef246c44d87dd08ee4c54347844f01a61c5497d44778d1e2c5c0b6846515c50b1e46c83290c9a142458b82c709ed11be46c832901be046c003850b11b20ca41f7846f0e2a1c74243446f87e61c6c36b85e50bc64d0c06f811b0d1e034c3cf87ad08de1ce423b865311ea227c48d84f70ed718cc163c053058d) (q (ReplayFast.packedGroup 6 0x38b640f81b89c4f10840394a7f95020d3453f4e23a0ce00fc7e5486989ae21a26a0c5c91a8132362688c6a8f631ecc3d88127191936a61f98da89c3716e46404e178c56117a70ad02923d2125c8ee4e138a62117a708c41d0af536a61fa8da91883039c25b40e581ca01ca56ccabf069a2b62611cc411845383e01c918f0485382e7058455087a3e8a705cfb9087e4882704cc7519720d445744e07844a086410f8a8099bb1614a03444d889a112c22b8f86889b47842268f928bd3171c64c41ed899a135c2f48b6719ba2bdc0f68cce8857190421546a78bfa1a9a614c14d029630a26aec5431ab9380e30f896097bf2f7c26384d118f51a9e2ff86a69b53182c6d44dff8f661ec46fac099012e083a6ecc06b085d3726051820e9b8b142444b4dc1837a033a6dac559161136c61718d151b2707f41a14c21802e00840674c158092033c014814290df0d3c4374ae18f6e15c42e285ec836b15ac3e083510369248e09b85cf0f72159c6c948cd8e920e7c466490f86a215ac4874347828a0d1a488c671052506d61d181370b9a06d2437c7b7042615ac09b86db012921a62638ae090270e5c60a41ed9ac207b409b8820865f0cbc43788692586204c488892302ee1474393445b9842116a6d6c4d91a9935b672085d6836b084c0da83dc921f04dc10e83a70b9e243c0dac88f1126204440f81b4812b052c37e809491a70e34469838e99ff33fc5934c3d83260a523fccc3d0ff132966b68ca5154936a630886a69b4b087c3a34da18cce19fa6cdc18b076a0b8c1c74d97847608fc1a04d93842617b446f88dd10224b340dac1b502ed362e33386809b0b00e48c788ac890f1a8424342eb85d60e3a6bccb2b074e2f9a6bbc049028535c63ce87ab06ce1ba439d4b8f97520d2c5c7454387ee0fcc2a14b979b8e2e5a6b6c565194a2a7a4abc95312ae18624c7c98b131e18626b4c1c5019d0b9e173834293a70d344e94d618ace087c09b935d264d357634385489ab3005c13340f381e6083a6a8c5bf0b822f3a6a6ca1d098628620adc54902b6150a6a4c09f052920ee98385ae8b1f479c90091e32296163c41d943c9a834eeca144d39822a11ca3c9c21f0e8e1b6c3c988cc9a6704dc0dc4a6986ce29a2695c5d326e1025604a87269a430df41494d1d81662c8a689c2e3255d34260b083468eef084c3db85c90ae24eec3bb4d0782ae14b2682c4db098e2872681c05f288a11c6238807a9a031ee42e085ec98830d441a58c4089ef089c27b4cff8b920e9c1ed4cfd86b60c8a0adc15b09e933e61718d1499ef052c1974cf58b5a169c0c8930699e7171c66e452f8df614ba677c14b02ed33a69a1845e99cf18ec70e4ce380be28bca4c4ce1a50a058a661c6fd069e1ca2660cbdb0b8a2f12652c5670ae22f6264fc41d0d4d324e9e68176991b04ac1074c69832e063c27a4c618fe601ea62fc1610689021602380848b1f18fc2c741bb8ae22a220aac03f02aa51aa0dcc1b903d206ea0dac1ed036930f6435832e986f2b7c6358351193d2f8e63a8c2b06962ba25efcc83097a32225eac19707252f469708080977f01744b04b798c7a366441d865094d729ac25e8a5e96e313246444b0d8ae215945864b6f80de14e42184b298ade15c465c48b5916a4fca58cc7eb00f52c5641d825895931bf40a59286958f15645504a89954a156c5ef4a71977e0d445d44a6f869a2a52534c79d0f561bc439d4a4b87060a5a2b6c56d1535076e0ed80cc87b74cf496283da945f4c0403d49e580be25824eec029018d276612d834493a71bf43944961807625824e5c4c917a5258603d895fa5c22402495c09b019524861cd8baa91af21a446b491b913e225a483c39127de064c06745eb8076113c02e8d990bd601ea482c22703b923ce53b83fe91cb044c04848d792221c9a469c0a3052923462858ac88be31b042f847698c3a52b2236c08d08d9030604380c08abb187c3b441798aba05e213ec03f04f91d1e3db8746919b1ee495342998c4e0a623c4c6290f111d0e1e88742918f18f446347e7807a1f9a461c041151122e61e68e14916b15c49fa458582ba1612459c3a326d522b601c8e48903b011c40e48ab87425042452c21726e5225e1f4891a90c308c447243db8f8e0f6a292c1310a4921162f09260881b187c206481b8c4e146c14c41338a1604ca40ac227277d1f8638893d68e8f15946a0432f8dfa0cba318c63114951c6e0c685aa8d1f4bd47d184371f3519360fe81f503bd18c626c84d7098629aa30dc7b30f56178c0af85490bb301ac107459f899a13642618a568b0f136426b84cd14bd161613083448a4f149c658856715d9149e2b1856f1621148e29385850a4610f47cf45858b0a149e22485268b0b148c7cb45838c7a095a293c455087e4812291c447086e3e9a236c46d1ad513de2f280e7041d13c610e817689cf08ec1f986490ea9138e4af89610c3112a610b8221043a2792123c559048d123633b80a70ba6122a243c69d0c3111f636486f488ef02942cf848a88eb026c14b446f8f921ce2230c75905c60edc1c781fd067d0fee11483e6848f1efc9fc413380862b22048c6b905bd00560fd82030bc200540488f6b048e04cc6be8ef3002204c409281df1e0606ac1fd84419dea3b9a1fdc58509322d92099c0911ed6179c09981251ded04ce06f84410266) (ReplayFast.packedGroup 6 0x4ce312813280ef00dc03b4f9783ae4a92701c7591c0538e610d8e3885cf1c2c1734cf7869e33da695c7571a55317e3888c5e828f052c0a34ac786321e1c18f4a898f161e1419141bb951206ec5634ad78f7e17b2546d25d151a2b5a7b8cbc3098e2f2a6d4cbab1b522c927b7c4d7099a130c6624f5da3ba3d1488547e1883a1f827abc927229a145427d90c09e9b443c816829d22ed3d16313804729253d0663e83a316c13cf67e9829f219d3bee79e8efa9e7f48e428490cc9e7b0a6c1508ffe9d3b3cf474e906a9e7b141c28f90648dcb188c022851f26a21b9279bc2e326613cce5de84c7176d3cc6310844300be39c278fcf7f08aa474a353c6a71b153c5e3778580880714642014f0f90d22ba221ccf2708723cb20bcc21d02f130f661e8c9c9e0f069c5d64ed381263b4a781c4ff0a2248da77fc5170a1e13f485e4b1f86da2c7a77ecabf175d3bee86f829f1fb92e865d68b2707322e8277cc2a105363fb2777d02922160a748b94eed85363c7a771d3451c193b8628c85011f693b761158ed9877a4c2276bc29f1e993b463158d8a9d9b44ac834850b226d3b2666784c7197d3b163f48627008e4b5275cc62322713ac684490970a0e423a756c1150a123e72755c32302460c6a19ac323066a0c82751cea30a3e14248e74ea3a376142c8d94e9f9d3e3cf47a185071e953a7e74f851f0a123ed274fcfa10a163e6274ec50922593a6e35b86e295cf4454830850b223915b62b68cac83072a6c5678ac3155e060c5734e998f86358274ac4cd09ae273a653c4bd194d3a467488f93088e3e1a748c4550892478255dc34d157539f602e8e718072463c95640d1895e03425e8c90100762f42719c62713c91b4e3698e3296772cec5a38ba9073a310a5cbcb97153139b62dc8ccc96772cec1d1839917392cee59183971675399e11c824d0061307e26884bd16e52a961a78c1e94df2e5c5378aa49c070edc1c84d97888e10f48d74a8f9b2e2a3a6ffcccf0b862d9a6dacb610ace2a126d4c39907462e7a5a0c39d18892afe55f8b2b072e2d026cbc35114fd33ce13a8b1294e329c454d4cf1a17a141c8564cd580be380a64fc627177d323631081549913093c3404c838f8a0f82042c627010930f62638c9695730d341a88ab8984f30ac2638c268247048c0a14b7f84ea0ab221dc43b20792a0e11d823904e11ec63d884d7098e31b23d8cc750986322206dc667059a1a0453480db05860b2433386810de618ac54146f38de6135c64646f39906133463a40db85860b3406d83c1044e199c3d2879d0d02093c35386f30f1a1ec419181d725c91ec63d2879d07821bcc3c682c3059a1a9c073824f0c02089c1ad92e50b1a075c53c87b091f723ec3574b4382da421a586c6ef0e752b5e678855b161d240e3e286af12064da255fc3a307322e8a546c5711b692a0e22f8465193e15ea448c5710aca36d2344c35b1b2e2b5a0aac29d02a915b62638ca28abb4cc461e930c866f0a7489741ed83ea081408540db8cce0b34340862b14d20b0c35382c90f4a1eac0f68337111e224c46592c30aba117c232840f083a12bc2a6933d0ada16c42688af919aa036c0a68cd90a56137c2d3455d8aba4f8c2b6ccf316fd0cde7038337069215b46d88b43146d15b65478a3707462e5c552455d91264b0c99e93e316522c6a19bc3d907c21f1473341ed85860b3433386810d4e18ac5348e8d066e1f041648e0705860b3433386810d4e039c3158a69049e18143d5855d072a0edc1ef829311264b0c0f6834906a20d345418abf0d120bec2c088b50ad91a261a181f5021515b63e082c3059a36a407387ab100e015466e80a9095e1a3c9938ae283db29a445a82cd0592381c2ae87c1072a0f7c44992c314d207b4546455d8f820b2470386f3049e0b343d2879d0f561e342d8855d06920d441a68323157e04c46d88a8311220f7c449881f0d124ce40dc856d01722b12448c3a307322a5a344d2c30bd915763798a69049e1f041648e0707c2224447d87a50f3a1e342d882cd0d122a34738856d074611345868fdb204a40bc81685130ab92c3605c857115bd2a3644992c31cd90cde33382cd0d0218ac53482c30d4e3a3433382cd0d02093c6ff834d06a204243e082c91c0e1bcc3448abf066e0e541ef889311224b0c47d8a8d161a1c943574a8d950617b499385c715e12a0e54184d715192afe55b84d7157d37fe08486670586163416686810d4e039c31586f314d2093c3008dff072a0b2470382cd1cfa3a3622f8e1108c939f63e083e111264b0c73e88b503db1f04746932703da17a2746c1ed16b216fc5aa4e7d916a39b63e085ec9bff1e943ce878d1cda0cde1ad8cfd04e20c6c02483371bfe033a738ce710d5e11442b88a829ce32ca4546456d8ae215b2736c5d7182a39043d8c7b10641399e5bf83a317c92ee654d81371771396672c849b0922476a72cd1eb091e477a59bc3f307e21172547cb3706962a3a3d8c7b105dd395e17783209cab4fa46754c9f8c82327a728cdb30ba9391e4fe8a469c7b13246364e3b80ce096253dc5b914f524c63db8571126127f64fe89ff074228ca406c80d11ed21b642b886c93fb0e6c1d389fc9c73087410989fe9c6f073c1164e33825e13d26c9d3e50b3e2922518c2e31b260e3a4f4ca3113d20d441a78a2a946329144fc834b1461)))) (q (q (ReplayFast.packedGroup 6 0x9d4a138e3085b3002476189371c9e09bc7398d2d05b2044c6d383171d8e1c7c30e845506f924e66b5947129360024761863d126e393c1378e73064e34b402e8259108208cc1e887a107a61ebc4cb87e50226369c18b8ec70e761c7c60b4937926e09bc739478984de00241e983d5079e39cc3c489371c9e0c9c5f68b83072e3a4c1888d2d1ce60f4c1ea8da702d62aa249bc00907a20f4ca2c808d06020bfc75b94711d8e369c1f781150a1600f469687df846601740b594248f1339cc1e883d307aa0f3c5f58bf306962aaa394c34b1545162e6b58d5702d113861eb8a6e848f15c426c888f1226232c408835109b61efc297814d0e52091c9fe861d00be4882209cb610b92334a1bec63d064e194c478926910ba096400682de815f3514057837d1be2001c01b8413268a0184069878901fa09a41378ee91c3e3a241f6823302d601f43f592690fae095c04982a527be390a057c37d1be2001c01b8413268a1e2410681fb1b02042c07f826f00f63a243f587f102d624dc4f38809127204e405787d688f7014c7ff437d80c218842c5837d0bca11ec21a8b0709a23dc223dc4e108f64d4a2c5c7df0d52162c0308b0786fa034c32888f7107222b46a247e3894a23fa2c5c4e108f63b0421a938888f7138423d85e10bca4b642c544e189c235123efc62100c113862708ef51dd117e607f81548b2f4f2448044e189c23c4c3128d8101120fb4209803f06fa08c4926882f0fae4d1400844e189c2104e2f185e500ba017c20944e19b02138477a84931dd113866c084e11dd22c1c72180871ed63bdc1f78597268a04742fc8dbc89c336041f680890b2e4d1427045f98606398a2cbc03f06fa08c43ef87fb257913860088d8086fb0df477485f90b2e3b021bec37d160e390c2708aca8bf317e43c4c06108aa35122fcc37d1ed63bdc1f78231277a360401f829d0542390c7538b070cda1e2477486a900c23e9400880890c42034c328934511e249cc3eb437d86fa390c14e8d811c8617845598ee90cc60fb4789934d0c4a08c46a280390bf1165e247847b9e8a11246a2437d9e262c1c77485970fc611ec6c080890cda010c9a2934d0c4a08c49598b071dd20fb442e87d706fa245470f927380ba35121bec36b06fa0b84731447b9e261f8c9a28597160e3ba41f6934d0c4a026c9aa8e6326ba49cc23d535d8086189495953558136010c5838ee907da4d34312823106fa0a5c32c85f98bf249ce06980609d371894a5e8e9a8fc7165c6de80111b02026c02481d5019d165e78986250f4e080c75382a11b02026c9ef866d1c520a5c1528e1f071e2a4477b806101a61f8c9aa85971d121c7c9398e1ca6ab10d42239353a7123b023f1d34d0c4a4d14021850b255a11cc41a83a90fc5138614d84e0a68b04540899344a69b1ae435b93459cc62a4477b44eb8d6e13aa97ac62b28ad06560ca92f4a65f1e1c34253238eb64b142d64e358c0238d298fc41d08bd4c6630286848cfb18a433e447f8eb6186423f85aca627111c7a253118c521bd2986c45f0b014bf61648a028d4318bc20344278d42109c25d52c587ea18a496250df8f3a1e6c86f52f5832200c21eed38f07b94bbe9d583dca5d719ac245475f832e4e0a3adc75b0ebe1862973c69925014b8e07384baa5c30144205454b8f5612bc2a54143803a00bc0a152d58cd219ac2d352c58cd61862960c463080d22ee35887b4915f22ec45752b78f9e1c1439c52b58046050a94ec4b11bb1355e024929c916f355c45b52ab813a4aa602480caa54f027406552a58d720b72950c01924f54a7e04b809d250122f603d87f511794a760ea93208303210c047828b03021f5a360c6c105bd4a6e39284570cad4a5e28082989b2700d403d40658c7a017444c806524d24f6a208c699252e2132001c3270486000c41785f70821193e43a87ed0fba18f430e871f02d601dc327835701ea1aa41eb82d08ff3044408781130ff1325e6c993e50992325a488c91127324a0294cc3d30e0e1ed293ac07124e94a3e382873aa51b007401580ca9a3b02d468e52758c9210ba930c6cf0d961ed288ac50322294976283912a8d8b1b1436187b4a47308541d480b1036d0f7e1d283de9d0b04fc0a0933e9d073a14741820ea443223c465852f0992526493a88fea40b1c0c3808618a3cf1f1c11191dda77205da8e7c7c9231f36bc39d44758cda11d28b9c7d106ca0fea8a5c7cf268e1c04373873a8e531bec2b08728a2171c1486fc41d2482081425d50cf829a1bec3e083e1111e2044465891309e2503428587268a5f05342b0852e9f770b4407886a51f750fee1dd83fa91734bbc641415b8eae1d4c3d1857508de1bb40ad84230ea907ae3e681ea8d2710749e8459386a24b02296c693079a223c449888b119622e441685930a5942f611389050f16077a830cd63093a39ca040c53f00de10c203fc081000201fa601c6450f691a2e345868d18053ffe319840a9fa7140428c92389f8308ec15f4fbb89724bf415f442d80d610b27dac22107bd216e1e6869310b60ac27d4c043255a4a6409c4fa784424d940824f3f9e7e48726d5c5fd1b551f16334867e83d70da458641e9872e09d43e2868d03d20abc0f581ef264507a6429885110fa222c1bd81e926d13e9600a80609bf708c402e8dfb0485365e28f8ec4886f365c8dc84372385) (ReplayFast.packedGroup 6 0x346c60b40c18006514c71f83f9011a397c0028ea106da002410383d1041607e410083d31b6e03041868e83064e2ad40b58d3c81830fe40468e5f1b6e044ca298e3f000a3a841b68f090d72147c1708f051a7a246c432400587f2023472f800328a638fc0048207041607e4100831306220c147848db71d06147c5fa400387f2001400180c1062a05a2060cdeb0006514c71f829d0c4e011c9268837113e1ff4417927d000a030424b8ed328d613141ff40c18f0e18a41438ee4800700146f5827d1cbe011c3138ea1000603042b982a1249a20bc42e8843010e0db414585f1257217dc7788ee505c21b1c2cc810d09e9000e6f5827d1cbe3a84002804707f20024103820b03f208041ea8d7b02d24f7c71f836d0536000c1878e8281833c046f58005008e189c3d48201054212849269297103620dc7788db70ffa50bc06085ad284e38fa002cdeb04fa397c023862700120f1478486b90496174475082a1118220bc41a884310ba23bc44380050ece1b7c2b986b906da25fc97c828505c20ebc1d6832b065a197433082a7023206946d1400585420a640028573a8a638fa002c627008e230441b889f0ae63c0441a88870ffa20bc42e8843054209f472f86b900120f14043836d12fe4be414292b905c20cac196865d0cc20a9c7728119000a2cc46bf45d19e12011c31383d1079e514c71f829d249a20dc44f85731e021e2c2e8851f1cee36da2e8d4531c7e0a7414c45738a32230a125cdeb008e189c1fc8d7b02d2092c75085731aae3c0477285d10a321254462424b87aa4f7c71f827d1cbe1ae402386270536092c1b6882f106a17c442188ef1de24ae4772866b15662b6c59894911e0109f6a2d8ef1170e3c2428383f9011a09f417d8ea105420a6624e829884fb516c7788b871e12141c1fc808d0c4e081c10587a103f208041e987af079e36dc08a827d1d42514c1788e3f1d061cf414e83ee970f516c77883f9011a189c36b83031b6e520c28482fd04fa3a825c1cb8b064e3a0a598c5070a323bc42cc8f008e13178c3844b1da73a0bba1bbc17d06ed2c6e35b8115289d2c1e2a0843295930dfc17748c18c4a2302545cc2316352a1e5458a8695572aac28e851122652aae89b8517225d2aa60fe838e8b7b1eec0bf85bd17f52a561cc936b02fa4f82175c75d05d529be02e81538c3e113c0a94997831a34ac2e981e12556078a4c6c291013e37224bfc6b906da0b724bbc6ef0e7d25ce7518eb09273412c8c1829d225524de10e93b88d830474360486790ce23da444c71f207d11b62368d5290c7338410748618c264c6241fc833202a123c80c4833893a124c8d8476d893a01041ff858ba78e02f2270c4e1179e0e6c5cf44e1874a0e5c62e43ef89c22e5a1d5c6270c4246e2172c61f1d710b6601f924d106602ea13fd1b5239614248484245847a3f02121c7cf06c21d020a7c7070685045e172833e800b0ebc05d83ab0eda08849434001822e000416c87a904020f4c1ea883f000a3a4c6b5816903aa512c4448e3104ea2cc42c585731d7e16b42dc8bf0822f000416c8ddb00120f141e983d5079e09fc72783ef17062e340a78d6b02d2512c0988e3106da0dcc1538e93062a07547638b1d0c4a1ae410b8245036220bc40c885d0fee045c16f414f85b2376c01f8243105e49a40a7800d07de218c004414f85b2376c01f947107a60fbc4bb814e87df09fc727800105b2376c00483c507aa0b541938e7307de3a4c18383091b4e05a4763804328e221844178789126e0fb44b98eb3284e38c41b3837306ea0aa41538955131a08743e08ac8926f0b646ed814f829e00223c4c00904660f541e7897f170e094c3eb43ef80020db43c4427f80020b646ed800904660f441e983d5079e51640468eb7007e0fbc49b8da705ea0beca4483031ce63a4c35a860f1d8e0a4c31282431c6220bc41a88ef1272265c13f8b86932f0e6c1a686de92730f4c1e78b8d07361b7c6e38a94926f0f4c1e894591d6e0fbc16c8ddb011a00fca388009022a053e6fd8d2c80030b646ed800904660f441e983d50002053c6d38169008651c40028b8512f6094c121882f0fae044c08a8e4f28b23ada0a7c00107a222241e78b9b029e0d2c54b414f800200241ea83d111122e14129893728e208cc16c8ddb007e25ec121882f0fae053c1e78b9b026239cc1b3830f1d862a5c5d28ec7043a1f0438e91dc926f0f44000888900120b646ed87a90f4235ac0468e4f064e39cc1b78d2d00720c1c74985f11d6e0c3c7cb8ec71d7e1e343b78ba69113002441f80051d2602347278327126d000616c83d107a62e2c002808d02d20004727400585b2376c05594532949000600283d307a22e2c41f8e9305b2376c004831505b63b1c42f8bef107a0004431c88904b100161e983d1171620fc7498863000a393a49bc3071ce5218e1e883d328b20bec75b81151b4d001616c8ddb000a044c6d383151d8e189460992a4907f0b646ed829b0f13514c71842d9801224dc727826f1d8634b4739863d00ba0c9c12c883f10c60b6416d82dd02261ae46d383171d8d0b663c4944b1c620024761863d126e393c1378e73064e34b402e8259107e218c16c836d1d260c4c0488ec68f130024761863d126e393c1378e73064e34b402e825910821e2411983d31ad6526ca38893905b21f941f689771d66)) (q (ReplayFast.packedGroup 6 0x1e324b1c34f1b4925768128495204d244610e8c8291ff3be479e48a987e20fcc22f47d3a06e412c28390588e9b251c26484db137a2aac4e24615a6b62b5a308c21f15c1182e3e983fa8c070ed49e9456987424cda2afc4ff2419154627c90a887eb0fcc1fa84c7188226f22a1c3f107e6148a271c4e30a86157c4ac855112b9157e2aa855f1381150e2a68b3689c7150c4eb854d0c2a180c308860b09c615a459b89c28a871d342a6854312c6159c488474d8ae215944ae468fa20e45ac14e90228a5b319c45544eb84061ed206bc7070681019e0c5838a805b0eb490384932069009e2518ed2803f0fc41f9868f07e60fd406b8027064a019c2968f45003e123c90f401f8c4e3d14016801f07ea017c73880f509d514b606b83f50e9a14b424791228fc70b8c1a0833f0f462aa2033c3f307ea3e8c7d688ff1e8a3d641348fb91ec618ec0338259108222a43f148ff87ea123c7d647f9891e3d12013cb3713361fe406b88ff004e180c308860b04e2099c4ddc2c50d0123fe1a4836706c6271c4a289590dfa08743e0814b07c2223c408891309e21c9c28f89c08ff3035c296874d966e26ea296c02d0c22007c1fa8c89059a13ae06583ac8487019420640d787e23e6c1f9920300be0fdc9058ebb166e090c8da826f06b60d9c1b1826d222e266c4e3894512b248548a7803902961bf43e0821d1e6209241f0882f111e49e493488bf1022244c47f94451b3213c439380d70a5a433c3fc84ea84872cdc121894505960b244e284db128d090e1a48b370e9a0d2c1a8899b0486271a3a6cb3712b1090e30186110e0e1d34121867e92bf257c03e463f8c7e38ea4dad0c70a1248ca4d7c54d1ead251653f89b5155626bc26482cd128929fe55683f307ea131c53f4aad89b62512555c3f307ea246a53fcc41135d277e0f983e6939708a41df930893073c8c7768f1a8a871c142a1497f83fa07d40f0497ba45e484c283923c92371a6425a49118ae2156c48889df0e0a275a488c54d0ab6150c4eb48c585c6053a14ac2c50529230e0c3813f03c1025636d856b012923061ae8d12910f18a434048658f021dec3da485f8b6a171c2df8b749037166c3b247e78cce19a43da47df8936127c81a40f39bea03ca3c4c3a3141d1d363e487408ddb2aac83346779396288a097c12f0a8d198628a83148cbb1b1c27a464f8f561e743a0437d81d60df22fbc6e70dda18622f8c571154517462b883da8b2342c428790ac8ae71f7420b44c58c8a1c1421944ad893a01041ff4483a6a21b8a23ec089017d11ce23e8318878b01041d7c61f0c7a23ca1d6c48f093a41021bec48325010c563138590861b132458143058d720df214cc7111a110a4622784ad08190a2e20e92e2850b18f4a51427d80ba2ab2129c64904da4abc133424b9a3a28620d2d3010ca5029e05386770529067693084f4830b49e46b7418182963b3c67b413387324daa086c29101d62442060c34b274d001631280430a06045474d85c908e5000e0028e5f28b63bc4103820b03f208040998f090d6e000c75082f905f60bc46f58db71d061894021850b255a20d447787691e09000e060810d072a04cc78480051cbe516c77880030002081c10587a103f208041e987af079e35ec6fe8db703ba045401e81a90fce20144048835118237ac17994531d061cf471f8a8f053e021c3c44133800a397c001800107a20f4c36481a105dd04361ca80051cbe000c0008207041607e410083d3079e06040868bfd06060bdc09986ef1af636dc74181a9151e2cca086c1810ece0e540018001040e082c3d081f904020f4c3d783cf1bfa36dc0608d7b03ba06a4599810d1d061cf4547418183020f441e983cf030a30441cf8b8c830b0f441e9839b157906061e883d3079e309460c8397173104ce5fe830303b904360028e5f28b63bc417b82f305ea3c246f581331b6d023e137831c800b000c00080050d7a37aa002c573000a3a8408680090466081c1e8820b078a07e410083d307aa0f3c1b6897b17362e145c582a705520cac196832704a63a0c1b38d3d152e3c145d28039043a09243e0882f07c2223c449888b102207c44168177011e06040ce81110e9a0612086c29b0ae500160028deb03f20804103820b021a0c1c74183151e1218940d294531c7e000c0008009053a35ec0ea9389019a10d407a8e7d1a7906963d787a10e7a0f4c1e783ee821b00146f58003000203046bd862b28a638fc14e810d07da3b94335868513061e2c24f8f00821b03046bd80051bd6514c71f829d010e36dc0898043001237ec69e40c180064ef400040058012081c10581f904020c4c18883051e1236dc7418113064e024442f800907aa34f43278f0480070024103820b03f208041f4800328a638fc0028041010e03046db810d1cbe044c0d28313060a3c24741851f0fbe34f20d2c10d1cbe03046db80050156514c71f83d103f2080475081dd053e06a458f410d818236dc00280ab0006514c71f83f9040e0f4410587a103f208041e987af079e0c04a2d82f305f23c248a68e830e7a3a840ee8c8f053e06a46e38a7e8183001400194531c7e0c44750829f05fe397c1b68009040e0f4410581f904020f4c1858b82800b000ca298e3f07f2002410383d104161e840fc820107a61ebc0468e5f000a3a841b680c1062e0c2c741873d064e) (q (ReplayFast.packedGroup 6 0x1a7a4a6c01f268d252600f932a927f007c9744755803e1d5249ac01f24c51a1e00f86868063007c0184619803e1862499c3bd132124c622384ac925f01041fe48c58e0a15d468744eb840213aa428c57b08c50dc610c83708a1f08841f044fd8a1e13f2129c07104a5167e2cf8c96907b15d4885482d86ba2312413c645160d1d2e0958ac885cb189c17241598c421c5a08bc159022d17ee1db8f3686fb1a741be44e3803e0a94122933e86e31ee46a04147846e051a1afc047125d0d1e1eb8a8e865b10d46d642d58886340a167c5171e0508be1098930830303bc713411d8f82274a017c2cf048a06041178275047a04744ca802f10c20b54555928d05963ff44a1849f0ea245d42e9894c85ab0b344a442cf848a06041178275047a047407a928d1ffa03fc7b4422f932a0b344c084d31279060611f823d10c24cc416a411d847e08f44309331023a0b3c0c08397059a08ba0c0c32d023a0b340c0432d85920472167c981023a1344155c2cd13110aa60739280845f26a426889a4830326cc26889ac823b060408e8397045e134c4c0411d845e047426989ac845f04740c08943072e24f20c0c23f047a2184998822e823b0b2c08e414387c2251c447411d90c200bc9b1811c82670d3c4a388de81bb26840be896a805f00bc2fd80dd12ce086411f823d10c24cc44bc817d048a0f3411c896f06da0dc44be814312a6262c3df857102660d241ac89750dfa251c0c082ab11d104ce430823f0472138c18c40dd8bf6259c10c823f047a2184998897902fa00bc12283cd047208ec06e90d321d20aa4153813313121f0c196897506be209a099c23f047a21849988979047243a41ba82450476434c15382a9026625d44998245079a08fc11d87c7146e224c44581f1068e20b2099c245054e0aa41e6893481bb17ec4b38219047e08f4430933112f205f401781330e960374167898909a2260206ec97d048a28dc445885101ea08ec16689890d1a0ac406e84d71c1e3d823a5c245079a185c30286130c1a0a9c41e8975059225f451b88930e9607c241ec245054e0b24413c23f04760a644c38245079a185c30286130c1a25f451b889303e205344ab41338bf6259c10c823f047a2184998897902fa00bc015801d127a031c0998827107a1f94806483d848a0aa449e80d5079a0dd441e8975126b0cb43e38933859625f241ec245079a08fc11d8299130e0b2c4be87c7146e252c445893f1315209e00e802b018e24f44b3823b1fe21f9605989808e97052c4ab45fb805e08fc11e88612662091413a82d5955608be4a0823f047a218499880d989a62692017c0d9005e0b241658133927a136c4c440d981b200bc11f823d10c24cc4122822f059a25f44998967131225bc54a868d05aa04ca117c23f047a2184998824512fa259c49e896f02fa035451b93671115047612282a505a10366017823f047a21849988978805f08fc11e88612662091430b802f047208bc11d85fb126a1d2c4d0896f13b628dc89e915d21ba03d444588511626269c16689a90d1a0abc06e80d909ae268c7b4803900f61fac93c87d715fe04748b79171083a4c1a3a5c23f047a218499882c91282136c16589a88bf72aac4e342d591161d3c3a58851055e037406c823d0472437411f915d047644f411791771ed218f43108039104e17ec3f2883d05aa4f6a4e3c02b003a031c4ed89cf047a0e747fe80b1138e250a4edc01d0056031c11f823d10c24cc44b78ffd139e02c44eac0b91291273e4b684d3127526c630286130cfd253e16689ce929708fc11d836101ad22c64588ed2868f1bdc1a3493f8df620b21afc23f04760d7c1a0833f0f360d960fa83e6828745cc11f823906ca050c18c4245927e0b0c4a5824509920b144a7498586b60cfa122c245058a2752196c37506560cb4943494b927e091426d84c7129525be4b78967073225e24b7c397074625a22dec9db12de26144d889e1016216f2122c0f10d4a091255ec2cd0d0124fe49f8aab859a265630286130d0124fe49f84d31329277e14e8f6893af14dc21849c7847e08e4302861306c60c64165867f09c7272c0a14197832e138a4e2c23f047a0edc99849bd86b20fea4dac2750d1a4bb435749af8f461e6c1d889df071d256600f8807018a4ea24a3c6fd02962044435891302ee33dc39381312815251666384c719d5249e2988e008b1b0e3c1c586750b1922e639587310f6922a60eb809d01910ee61dc81e08e9b136c2688a1a8a87453449389af136913f628984fd241913e6287850d09f24842271c23f047a1d8c1c944378b5e16a43ab85de87eb201c0ee43f3843a22e4278401f9152007a1f8c6230801007e2a1801f07ea1d3200fc9c706ce22a400f83f107e610dc4e28aab137a138c264894689c722a400f83f307e2271c1b3843713ad007e2a188a9003e25621fbc7850d09007e55e88a9163e22a4271801f07e60fdc4a28c4b0af126763e7873a928b2af4598894506962672598c2c915792c7e26b83f4961b4a3c2bc873e957b22a455e4ae18f922c3255ec5430e9921d643a8830955b1e943c6499d859a267240cc7f7103206c2554c7b90bd929fe06a937b24710cbe10f87bf0dfa052c19749c79152271a4afc03b12bd275e16689c4938f138c2c0801e92c71bf44b149c38dfa0d3439349c1a3be141c8f9499b8f46) (ReplayFast.packedGroup 6 0x3ad46f284490c4e018406980df24b23d14738883109aa51a207bd3bd00c2034c00381251a32377401d844901ee123c30f83ff1132226c93c926924fa1f74a2880071a3235bc769811b1b9a366404d82a510990496092848f2625049631080d31a5e049422a925910621f7426d8650824b001c6978ddd01be115473840f78c3e111c24780df12c1004e10681fb0026149407b8ebd024a4ef408541258a4a03dc75e8e5b1a7e001c6f685bd1afa110407f854f033602bc2f2812514ae3c2c25286251cfa2c5a2dec52501ee4ef475e454f8a9e4ef46be454f8bc217942498ea51dcd03de72d8d3f000e37b41fc862708ba103c58b8e7d1e8a03fc07b8d7c8a4b001c6f68d3f1cb6149403040f78bc2179424780f68a4b179406980df24b21884738883101ea1f7432886a90c61004e009836710b1142601c8e1c8413153c2b38ae4840731c42ad8ace834b32ac2ad8ae280270834104879f0bc607ec10187ad002610d41418e830e8232d2009c1fb0412069469380071baa083410185090dfe3a0c2928e7502620184009865e8a4b202c9de80611cf2359407f8f308a1314243f688310b79142601c8933290a196a0d2c0071baa349c10682090bc607ec10181a51d0615ec38a803900c200440698d651c3a4ef42278e74834b1e7c2f187ad0a9a04e63a08a8c80f3188c8a8406382e61f9200ac6b9064e239493b8768800f001c13785e3002a14942bd8a8d1b721f947858d3f006e018430e8079125a2c3c76a850b11b23bca00ac0070f5a09bc3cf873a800f018413780070a4a004c0cd80af002a049473a401584de149400380130a1200540d280df006e3dac0b5807d0fd649a4632832700c60c0472e4063800e05ac06f803700fa1fc4404819b015e178408a81390332018a284c5e3086a11ec2bc88ba834b09bc003852500261af46974013802a034c7b585e3008a187c0098d3b0dba14242bc857b086a0692009c61f008a034c2f180df089e004c406857b0e2a4bec47a87f3113e01f444b816b0a123a02406c20d041207ec1018e831de601946e246dd808a349c69d8d3f118e203436e42eb85d6186249dc19b1f7e02ba0d2c715278a10020d1c0111a19004e030845701be034c2f18013034622440d249338072519214bc029052d22fe4fa855913f10fae93e88bf07d523fe0b78f9c8fcb083410481fb04061f9245dcebd08ae34ba441c0ff0b2d16de50785b7141121869518045161521662f18a8c8fcb3a0c69f816b1b711bfe0b6816f1a4d16f692c80608337066c37f44839c362d220cdc5b103f6080c2de819b09051e3e166859e8b7b16f42f0878e8f4f4b7c57985671995066e2de85b10f4e1e7c2f185e10bca0f043c68f351d4a37f4377812d262a3af4779819b1dcd1e4666b85b3199d1e3e3c785c10b66336a2dcc5b916d616dc5b2478f99a616dc66645b98b72172466d46ff8b7a178430bc6170b8639b230bcb650b662d82309c60f0c021a02302cb5f098e2d9a2decef5092216f424d8eb48b7b127c9de8d7481bf017402f80de89070f040f04379802e52fa1b2c565264d0cae47f913d1fe20a7486941f18dfe341a0d8c359135e28c41a1879906c9065e35988ba82cb1bc43748618828b011424a83fc820b05ac58d40dd8c4e011c283848281b30bbc1788e40818f00bc1ca824510c2031c4a883bd138a0f044a18941127624f410b817d01b2220c44992f127190366063802f10c225441e0893b138a25040be83bd1286085c1ca823f0472207c06e80d9036204c456340dd848a031c017886112a20ef449e83c1127627144a082751286085c1ca834907b2223442582a301b3031c4308951005e24f41e089d51275031e430824501aa00bc015801d032e0ef44e283c1018e16f406e80d912ce25a44b680b527cd0366430802f032e0ef44e283c10056007406380dd0b7a091406a83950c2e1814309860d01b225e40be810510b2220c4498fb507b21e3c3c887c106f20ac44c78327129625d2082c9c512f205f401783bd078216f43f28803103e091406a802f072a0f340d8810503e205944a940d9832e271406c80b110c200bc0cb83bd138a0f04015801d018e03742de824501aa4f9a06ec5bd048a03541e6823f047608f449980dd12d62684058827512fa3fec7f681f1065605144c289988b7b088410a896a832f21840178197044208544db83bb12e1065e430802f12ca26ac0cb83b50762278c4b8817f132202c44db802f072a267c449881f0b79267e0178395047208ec1ec834904e116f60db85bb0b792596430899112ca05f44b8802f077626dc12280d527ce02d44e84965848a03544be8245079a08fc11d81f1028a25944c2899e92fb091413a802f072a216444182af0f2a4e324b2c14b12c924ce017893312f921863b3886093b710c429149d3a186491485645d980de17621dcc18b0771273e11487cd077e063442285d32749271e07780309367031448249ad813a013406589a98c5619ac55e49a78132370232bc7ab0f3a1cea32ac6570bde19520d1c037034517de3208c02803f007c2fb49a5803e4c8a23fc01f08fd1d6e00f875a832b007c0ca4149803e05224d1c01f2751056e00f815a9317007c8a54989803e48124c3c01f1d091a2600f86889303007c733496f803e3372243c01f090d038e00f80e292af007c95f469f803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22be2248c9e89bb129426e88af1da52d1608488b9000e209a179c66305e52ce61e182f114ad0bce04984a524e2106a14ccbf5168a2ce41cf8b5282c31c440b0834505e60a625a2c397074a2d12270c4e1188a0e7c6434bf587460ea41ce8c4c95d7098c5f84ab9957231e41cf8c4295730e941cb8c56869b2ae45758ab7069a2b3a5f9c441041e0c825f8c6790cf61d545c14bef8efa19a434241638e0a058a3a8cc9b180231ac3a88c4e9573306c1a5835118592a5676587ed15722b423f6c7ed1c4905be0b78a949497028c52548618a3e21825f6cb370725269e53690ca8ebb01244d3454f8e221792097c12f255d04e61e8811b02721d721c1c3830a9d2fae4c4873897ab123c8214bb7a6961cec38382668293030c0a443858cea0e1252bc76317a91d962de87648327073c52b418f85f20e4c0c9818f1301033e27480ce841b00841064ba79b224abc7004385870a0a4a5d2c479260d2e6e1e080cc973314dc2bd4b97800e10c25c6c22703bd2e1e67a84ee970b19e43e5867b0efa2e0e45f811a96cb1e8c1c0834288770d740b2873a88732d9421c844f08752dfe304930696f71c1c1ae8ae096eb1f2416c4b65a06240e42218f24969f146c32f4b438cbe147c8ac4b378cd21d763ae861896631c243868618963f463c2c04b1d8846192a58dc4c918f52c5e6d7819d0a852c3e025892a960f18ac73f4b01843e27aa57ed32d088e11547cd4ad9803e195a564c4c714c905be9798f1902de3ca2557c479155704a49834a95a5e63c82548d01d0e3a40823f6c7ed069e3072547ca8f0a3614748dd4a8fa36e147c8ec4a8b8a32424a53bc51f0a3a484a536c5150a2e144490d48bf8e1e1c2c30c47758eea22fa535c537268528c69698a3094af5304065816309d119ce339811a9463134c5354a098e5a1ccc08d4a018e26046a4a0c66d0c31083601481628397445c833851b225d06fe10681cb037e25021c1c38301f927fe3be878302351cde3978737023527e629b8712931b26344c2c173130927d606d8da093cb2d3c1ce8c4893c70004694844f1d51278604685248ea71a143a9861893ab27844ea8f9293c3275421f91e493ab10f422a8f8893a3262439d49c5817202d450049b7827e038a4d7ca33073e291a182c71f0c3a0c124d5c78d0f46192c3aa49a18b7a16e4342499f88be14e423249998e2616e2175c3910ec20baa4a9c62d14cd1e263c4895293235164a30831c91eb23d4816498f93ca46924c6cf3b02de3e3a4c2c16b214125f67bb8b43235125e61288009041e0ce42de861892eb02646b449718a6225be21b85d6851b0a34175c02f049e0baa4b5c4c3147d25a60ff896783ee07824b2c7a30f321cea499c96512662d1a4b2c3a507462d7229dc53b067a058a0f3c28303ce17524abc957074a0e8c5bd4789874a1e224abcc9107522d2a4a9c9ff0752291a4a8c44319c5250e5308a590db6298a4a0c16301f90fde31483f6927f147c18a47f18fe2226a0a8c98902a124f63bf8440927701340654933875231e2479c61f11e5249e30f8a770959243602e863d294d23d638f902e91cb2fdc55783511809236627480ca918f066c13348bd9a1e1cfc314898891773fa438f8fea9173042408380fc9107285c509834d14490cb61968d4c90b3135c42c486598462b64545486399160d2c61d4859898630e2196c32d09922eda38bc6250e2d20363438544901719b4690447d807e11f22d2c5a509d5201671e8a3a87d71d6c2d6413d822a06ac01e83eb100a04f2404cfd9220606ac82e47f18fba1952052c0a509151fb61a5835118651f9e127868487670ecc0538e408fcb038c08547b58d1a2dfa3d6ce410da51e7e07f8f9483630b8c1d881b08ed3116449344e389c60afa3a1c2b3014d1cf6036806901f91a760ff92d724ae1a7425d46ff8076127444146dd8c3a4992362c62326ad197e32f86c52182146485446c58a02140c858465f99e2432a32dc75907661e32321c56b270117de05180fc8bcb0d6c4b7426b8c4a50c4135890c8bb31c142ba8740800f001c2ec45e3800e17da0cbc007032d178600388b881e7001c07945bd800e1f9a0cec007033916e600388648b2b001c431454f800e2632292c007163913a60038df488f3001c9304441800e1b1216cc00725310a0e0038742841f001c9ce420d800e4dda0fdc00712ad04a600381288347001c9cf419b800e190a0a8c007127d04e600392b0824b001c942411b800e1ed207ec007041d03de10b839925de4ce206fc43f094a017c45e84dc81bb001c2ec842e81a72df42dc40af9a2a1bd2031c5f308f101865368cc709922982009c1a905420b62003c1250026001c49d8594800f1eb400983490f3e24ec39e8007033602bc2f185e1151a17542eb8f0b1cb60664312806100c636e4a10800d1f5101863b38f351bfa3bcc75e80118d6e0372003c0130692001c3cf85e30f5a004409c8dec8023001c68c8013041a07ec2f2801102d6018440593bd15fa37846aa810b16023792030c0f700c100460038d8f000e04c400880fd1aa9004e00380df002635540a880108027049401c801300c2034c98a811b0505049606f812502a304c40cd8151015d049606f81a2823710d438a8e1c81fb066c27480ae81ef377430f844f1d5a37a47b58a911bf201e46e840df81fa4ef400380f71a6e) (ReplayFast.packedGroup 6 0x15342324ac1959a2b741cf8ac097f72fec2b3856515f136e698186509b6f49ec00d819c9b5b11e42774d6b86364a541914ca380920c8a58dcd6b1635082652684c91945069610481a481bf03fc06f4c67a36a02148804875a346021487c435786ae21d49564a0798ce02e405a8a0698cf2d840588a588b4b075c066428f851e0afa2afc5a501f905be633816f0abd261670c8d8b057d019630f806482df05bc4c2816b053e41f26d1c34100de0cfa032c06512011a963528da29b4f369c7dc84471f35369e22a8449242936968a291d3203a0f148da4da381e20afa6c7c4491e8936069ca86189aff188492c863d1c092b361d2839715992a4608d85e30e2523ee00b92b4824322fc1a0411f8076011479c40c99aee1394090811f117203221fec3fd1142003475748e19522408a3cacf45242d1dde10f87bf0b9208bc1d487771892238438f879511f50a4631e829093a7121c154466f8e0a343a2d1c22b0fa20f9a2afcf291f1e0a7c7b644898cde12242d184b301f9154624384b48a2349142af85110aa1157e922855f13a535f685590bb0a02430a286c50d0b2135ee0d38c6a9aeb069c6374d6b89a612f451f4cd389a6069c50b4ae79d3a2b9a626c6210fb718f43ed4b9f8d3e0afa0adc70501b61f240ad811a92432e7c5e7892119a52f6e626902c975b3f1c249909c964f41ec837909b05e642724abc4eb03b9074e4ab8bdb175a0e9c59341c783a6071c07e4bd389862f4a4f8c1950b5d0c364f884db06192afe3d787a10e71070e0e781c301f904ae25e8bd2824f049c09549e5957e279477e4d699a4e1a0a5a7cb1d0ea92d0e3d787a10e81197e5a1865f0a3a2d3a6b2c6290b7a1de433f45a58b4a2f526aac66f091519ce3e4873a8cdf19bc3394b0389ae3262434cf0f10d2130c5814d51890e4b8a662d2d314be13246624c3d9ede30f24fbc7ab055213124f8c9f7098e27c26a6c9ef09b62bda6a2c3d30e0e16f2591cb23175135063e4878c97070f4c5c14beb8f922faa69fd0510352430a69ec0db0b7134262b78d0896bb170c2e08b5c99ff33fc5ed474d8e9a2f2a69dc501246534de52c84db199d33863e48ce09877069c52047338e6630ea697d45906392dce5b984c9141534b624384ba9a4f18a43bf85bd0d01347606d89fe8be317c45f24bf59c4600f47f24927924e2fd488c84991fb92fd624a84971fcd249e7f091130942449229dc447124d01b6036853a8dff112437f41058a160412197c34f065d02563db80948aa708742a94a7788862fd24fac51714ed270e16689f4904f1f044e141458a360512368c21923a9196e3e6865a86cb1efc1b243898da20e22037c06f104d32fe33d8679059a031c30c419b84a2066a53fc21514fd165e01d8596812b0d3c04a45538aa6433a58dcb1b14792ec68da848f238d2c2e80e8493238d144e5538bb08a1b14342894a6d997e132452c45919a3a29b42c843fd808a2c2c1fe4d1da426485c28e90aa934f347484484ff2365144e28989a69a3b13ec28a908e9a370c7c3a583228ac7158c1044d19990e17245a4494d893e126c812485f90be25325a7c505169e4842686d30f0b5d340e65e8aed06a231e260ccc191a06127c80a412b825603f2684c56315e1038e01780e29a0f1b241c74d03983246da1eec7bb07b933c63ef9051093a484a666c21f15a12d0e8ac8b43266a197a209d3f108252f56094819c8827104c2e085c316d52d4e2e285c716a52536666920917a91c2633d87cb129a1d543844aeb8f960944004823b15d533ae66e925a96632cc408d4a97952e2a621b8c3a106e1338e3d18b3099c326245f587790235337606180c500612fa61ed879289d706342754bc182be05224dbc02f136e0c8a596c68711712a9e59683a717d10a061cc82808c87084c3214a97954e0e6c54b4bbb827e05040184b9d8f821eec5f4476587362e72275c20109d6062c3b24b2397820e9c5914aa19776155c2b78aa099b73e3c22a91f899af3d4c0428f8697772a6c2ad8bba9317065c2de86290ef21a1234bc8bf0c951a564c5870315c1059634a869702ca195a0cdc0090335334e54e8bcf17564fb45e2479397622a645d98793175933066a88cc0988f18744864b4b988e0e745a54ccda41240da4dbc141136d331e7f3829f21c532c6150829b200904f6282813c995746a488082a12039327e8129109053a45b2497c1fd015224d22c5c0410b1624ba62ed45318b916564d1859492b300bc4ac81e0967b0e5c1d18b3c98771cb461d4389871204ac1774c97a34a3ddc87c8f312355324680990f9053a4582647c67b0cf21acc4c489d10ef2065a645d17520560a74886446d88da05a263dceef18f6400c14d8fe498f70a7c15090e098cf46a480e829f22cd30b63148c2c98bb375c6b3829d1c5d315e0148e0c90b7038442d4c4d892647b25acccb10b922d62624c7b925b92e364038b8c987716f40b2485f893e124424d90328c2f217c30b4c3988222134619c021086530b622086f4984b267c2bd4c23884615ea60dc57b08c92c763868b1c866f461419b90509833126c24e901e89db13b49484c1789363a1a609d163202a0a7487d4c038c422432600cc0108aa11248dc4c019ef2111c7c14bfb9bde33425fbc3c305c60e4a5fac62117e904960928d7697eb00e467144dd89261372082c0370209)) (q (ReplayFast.packedGroup 6 0x1ba6281920a8ceb1eb4a2c45f78bc618622d7d10d20be06ac7ed44c5819a05040e488d8870f3cfc99990bf0a0e42ba14bc675070e0a5c29243ad8eb616ba1c1cb3d16822d221bfc05d0c7a36e2148c72520b5092e022803b1e75086e2e181a6813f027c2fb420380023d1404541a383463602100c01b13b907866a48382838f295c053875e832701ac97b41058e3e1874082416f97562a745928bcf178a243c5e640d780362e92056c37f067d025e29b8a9081070df4619406f92662c8a035c9c50495019604b87cf00ca035c3838ad50e7501960358097286e1ebc5708715000201bc03286e916861ea41e881f904020f3c16680c702ca1aa4138831306020c5c04187e70cd602b4269892a815b1f3c166829912ae0784a6085d5107636cc46285310a462ae2041c0091a52278c7548e4d00ba195431e8327162901961e883cf04e21384189806480df0fa40048233059a1aa46928e8b00de017401d863d0c3e113c97d8e1d121a23c46e98301062e392c6cf81130fae020c0568d630096032a032c00100123aa44f1806480df002469282911d1501ae166816f012e1f3c4c882cb075a4a3c138873b018e093c4e8866b0cda323c4b28203059a09340c9824f06221c0c3808395018e05940358a9b2502154421081ff03ee103c6e3818f03be086c2d8806f263a134c523406f859a4c7426989eb1466087c3a48c4880d7167c22f840f098a01bc10d806b10be071c2ef499182de0e5404b82cd018e1f3c35482cb191e0eb49478271049a1f9c0c9866b107e264451e8a6313de4fb452c4193819a032c0108192875b0c4c138416f812e0b3406381650f9e080c34a82cb02de1cfc947873b12ca1c041d68a3504e2093c3f3866d0cd62a2c58f4a9ba5021544077843095171f3c39d87030e02259494782cd018e1a540b2845f081e086c42f85df0baa373c2938d0d1a5e36ca10dc98b04362a2c1a58c3117222a3e1d293ec95172a7457883a526b1086e51e8c1d18fa31fc568821b26fa4ecc6804a35812e0b3406386950d5209c43f3866b107e26445458a1b147a0e94531498b990e30d41a58afa92572b344f346f197560d2c5c843ad819a530437893ef1ad61494025831d019607241d646f1961e328c495416f946a025c37486f105960b3406386950f9e080c571898b1ae61a1439592c50cda369c232827115360c5c0b78adf151e3852571ca35012e1bc416582cd018e1a543e782031596262c34280cd29821e8c382872b0cda525c6d3846527de36cc1628a9b0baa1d4455c8e58946b025c16680c70d2a1f3c10186a9159628d4395898a95ab0c041384acda92a285a54dcb8f15352a3e57683a5159d2a2e8d591a31eee113c56643ad841a13a204cca8f21122a2c84b40978406025c04c82cb075a2b5453843ad859609c431686b30d62026404b8203059a031c57189e107a6317c2bf8da7186e1f7c59980b5206a41441d689a10cd622fa599ca3b14a60d444f64ae3812e09c435882cd0096032c94f859e868f02c41a38b3315020d3c5a84ad587de317c2bf8da6954332bc571835118dd0266138809704061aa435886b30c5a2a8456a857f18020b34063809920c2306441f89a10cd6338a56acc01236a407424e8da4954309c404b8203059a1aa402592a70b0228d66008f7f228a46d48e98bb11541026616686a9013229224fcc0a1091527864f484d9069926466008098812f119404b899105962b52497c341067e22fc102866b125d264604b846505963712032c0651a510f1662f8a94812f09c404b845f08ca1ac41e2883f0cd61f9c83089f8878b09c431682cb012e117c2078465086a0b343548dc913c20e5404c8a3d13de29845f7821f07b2065c4478537119614bc52d40999322026407f8f79078a3d7a4f0c6a9086a025c6e482710596117c23286b30d622b344f089f98af60b3406384230e1127863f3948b1ae613842de87e313f102667909015007602647f749919f0603fc8104921814203f204cc63d204223cc80a409788be1ac4166809903b62484066827100962e6c0658d730042025c94f8433133e305c0e14921859a0b2c04c8e3708be1ac421a86a904e218b4025831112422fbc0658197253e01bc2744921801200044c88e8a8133117c23286b30d620b340638a35019a5304162827127be18b402580cb0132248433c8a7913c2308c18b8dd118b1308e3c68c230ea9316649e87790bc632fa490c2cd04e2012c065929f00424a9c31680cd08be11940638d730fce149c2198c5f0a6e24842de8c17982e000251ac2cb0d661ac421a82cd0d5209541628271159a4f7c0258dd514f2032c94f8bc3146a44ec8b18f67154245a251acdcd072e28d42648c5893c302ac0eb87850ef60c745c189e09bab09c431684e11ae6149a6e8c1f903c12b561668ad49b9b2fe413a8c449b9300240008e8b078a358a6e3c18f078536f616280a696432c840598a16935f26bc1d28dbc9b8314cc7284ad59b822b525e1cbc30992286a6e2ca951b83317c2bd4dbd948e0e5c51c4add952a2b5626989e89323047c1d7492183ae17544c8875b1b6513862708920959b46ac7bb91a322862a8601d83ae8a4f0b3406381390f464fba226c03b008e3d42101c54d059609c456688b50e7e343c3828aa104060c4c37781a5089a0e942934203840615bc2ab8ad4959b) (q (ReplayFast.packedGroup 6 0x80c2df81a687131efc35986b10d520a5c20984fb09d619440f186f90c6e07e43cb8745032d0a5e3e982a10dd108464378cc119a504ce2d881a681e7522c988835b08ca153422f82c504de09b41658349086a15ec20e899f084a14c429b80f30266197c0a1ca6514d904cea4593110d5216c40ed89f281e7522c98886b30d621aa41908a750cbe0c540cb85bd052e0e2409980f3259608444a3850f02860e9472c8a6c928f251c520413383ca104c0994a75a9164c4419086a90b62079c17794c113e7490c1c38c3b034e251e2698c7c8a1f27cc67d8a75162230fc3e08947111e143a4f9c21d044227ca0a1cb9d17b22e4c0a18a9e870f0b941c34133967e334c0d38c8715a232143dc821f0265088e1118b0087bb0e941ee4133834e2b5c60e813315a10c560048001062a37cc58a808a8bef16f42fb4aa585ca140427e8039154a4ab24b1c617167d21be54e8bcf17222f344b18bc4840308046bb47db943e27ec5098a27144a21bc4f3438795ce0e1c3ed9070968319a404b85bc95a711e45484a81802e008c5a944a989522a0255dcabb15a52c5e0cd8266962b18f429d4a65897a134c5324afd93122672564d1fb23e2142c8504aa590621f7432a895789f6255a239c473064527f626989fc814302846964959a14a417c83d8f3b1f8e18842fc49418b6a2d3209ed1f723e240a48f4813d21411cc63f9800d00f919f6729867d0e621cac2de486380a23aaa367c3d312b10bae4a582ea8ce32a94431450d8a9a14322b2cf6f1629154e0178b408a23153428844158c4a1052197c565065d13b61a885528323064427643df8cd21b3a147c7bb07bd03a6074828e857b19c415e423d847a25024a7c94f018d0aae15580c694ff1e6c58b4a018a1a2bf24a3c34f128d25e61e68a7e92b31f2c5f8443b844e2562175c70708750a3614682ea91ff08fc4bc45158a2a23fa4d2c62913491f563d78b448f8b38d43e287d51401196e663902e86530ca426d8ac88c034e4432d8a6687d70fac300930e998f45e414e9110994f03fc66b4c8ba0e22b9c73e8e9e954b0d445524b5388422d4a33bcd050ced2cfe6538cc719150e5e1cb8b3e96e728d46d0481b96e6136c40d8b729a933f3482c850b209534ee81191ad053e45aa697ced71ea534664d181e284bf097c15f4d0d93b208146074d0184da1a941684cf5a63e15ea4b3d24f237505864b3816119c737f42324383870636a2662c9c71461259e0b0857b1bfa259a658c2a11df60a6c24a9000991f02cc50f41878cda15749c8416182c218ac70c818682c30584232474da982033453c82ee852f0a5c08d46938e9a134c2688a2282c305841b186931461305e3c0877b012e16e2349c69305a1061e0b0836305a209b4647416186461af423283230d7a0c8c31686810d0605841e787cd0b7a2e6422f416186460c740b0824d0c5a1a043358613045a28c40c38c17024e03c41684c1787aa0b420eecc1705a1061e06389c682c31a0c191862d1c3229e46c5831d0c2605841778187298207740f2857b03f216e4657c53708bd05862bd826902c12486490820d25d532a612d82d0857b0af46a44921814a24849754ca79962322a4b3c96708bd328e12d8c5e991f1a9451846dd8e3e1b72349c6930af51d7e3cd875e98d3380c177418184c205740c04c578c561192624cb370721238e209931c89fb13f44714c3d9f0a3de42838f7c8d1322fc3444c35a172124c7e84a3988be36441384a0f9f964154285904893fb391c4fe8a390732283a619cfb102023ca2611d02b01fe3e4260bd2db26860afa5cdc01b00a2395a0c4d0551fca3a6c82440a9831202a25c7d3ef1ad91e7e3cf902e951749ec0cd8d58938f271c243928089ff13fc28b91f485e7124c17945878b0e2a2a5bbd229092641525b6d0c3247a142c91743eb9e9206341f549c18aa228c2172c9c105ca447430e911a8abf14d4299855e96a7271c25d4a43832a0eb2366c6450d9928fe51f8a42969f174c5594967883a28c234ec4bb0d3a259a5a0c98715992cf69408a30892f477c24b91ea95172a2c26892468b2b05042ca4b3392f62cc21b8c37118f12c8e336823d0c92364459b8b82962b30f42688ca6961f38042a38d9086e30dc45a3460996a634621f5d30f1e9218241f54ae38a624d0a518ca3119892b561c5865e959b07fc0fb81dc839b07346d34a3f898e136c51f4aad9976131c65448eb8d1a23aa4e3c0eb138d01a603484ba9517161c9248c9c948f12ec07592ea946b1e745564a0585ea1b524cdc79b1335206e2638a0488a73b8c752445189de4c1c62b8cf4888b466c24b9010839b114c22284511f3d07060e681c101f91b3e3bd86cf10350dc61b88c4294673cbc2498fae93c70c8433a85428027021c07a801293bb03fc68b49c58352415a4e0c2e50c4a188490e497b8f4a2d3a280c97b0a02270225fcb7716c212fc5b6499188f24c3a27dcfd3132113e627c84fa9383445488e4991a41e140c90e497ba26e497488c4957a47e486428392348dd327048ff44fd9dc23e642818fa08943126425091da89f313e427e85190dd113f627c8d3b242d0e2e72086d3071513ee4bd84fd243613ec91b438b871a0e2c3678c688b5306342d4493385ea19d432f45018a321404896492b8e3a3fa23d6d27f0c7d1d7e3d187ab0f5e2cc2052c66b0149) (ReplayFast.packedGroup 6 0x26ec5c091950cda292c9c88d150fcd2e0633683951702061c3f34b81858a32225b8c4ad232d1d76166875c96a30a6c150917b27be40ea596cd550052067234ec69d25952cae26c8a58964b0b44572c2b904e12a7e11c82d104d22e7a500cae501f927ee0178bc124b509ee3d587b31a4e28d20f7c2d106d2272a0dbc62504f64ab207cc1ef01f206da2d6cc8f1789152663d89fa8a8b15242a2879b0f4616b40ce48e182820152148c8e1052241524fdc1e5047e221a4efc7851859260e59d8933a5fe01ba0b1c2d902c504960eb81248d1319e433d8688910f221c5924907848e164a443c4d109a62cac16689fa90bf069c63a48598cd6221a30ac571043e18540bb480d9a123262296c52d114908961128ccc8ebb1d745d747c38c4a189c8dd475d859a1ca63948b948ddb0b3443487b10696216461346d384d20192034cd9100d2099a301cbbd09b628622f4cfb302023caa2e8c50d0dd908564c18d2f0542277a0d9c215016606ca287c07b2602318a25fc36702bd03ce3df80f282bf057c02682cd06b60c1c17a830b03da201c16180e3276a184c06d81871bfa12fc2e8850f08ca305c22f450f9bce143a2e8cdfd09ca2cfc30b8757260a4a443c68e0d261e2cbc86f850f916a31ea25fc2cd03c63a3409541e3859a102a071c22703c604fc0a080e2881717a454f8bb482bf0134205802f00920b343ae86830c26036c25f82270186075c09f93bd006222e4003815f25c6117c291857b260e13e42b644bf982a0132205c307009908fe11f94011a7d08fe8509029035647da079c7c317c90376340866b13a5029626b8b66809b0b341ad836701e608fc17893b501b6013411383f5018a030c20581c50ba60294369925313322acc9de880d0552119406e440b9186180c30982ee814b030c062823f06ce0714596857a809b03cc1b3835b04de013413684bf014a102c23240a5900e0b3407a80a505ca073445a8b71173a21bc05c8b50897f09bc07993b5009a09b406d836706b60b3407a86131bce10d420582e508be305c2bd8b2f19160a2c229885f1d91102e16688070c56388428740a58c56102c00d850e809b4ed406d80f305e20d6c16684bf1252184c9a082ef05864f7c1c889071c82029402682a908ca159225fd3b501b603cc178836306ce0d6c1668a0117020b0c9ef89290c2603649a082ef1566241c154804d0ba2117c60b8933097e0e8c5ef4b8181e64ed406d82f106b60b34494861326820bbc16193df0722390405282a90ac92d461668a9f89a22ef2500d3b501b603cc178836706b60b34494861326820bbc16193df120e0e44720804d014a0aa45c0845f182e39644998ec88ddb1bb42c88a011e89251e6d58a67128d1e4e5f48793153e33fa1fac22707e91a5e34b8c9507522d422f4c4cd0bd12e765ce8f45229e39f47cd4b9da22e435c5df8f58972736ac31589b114ce2fb2320c3db1751034632080d08ba30b3409540f381e609bc19081cb8f164ed2079c26f06c60d9c1ad834917264ed40e580f308ca0c842bd85371a3903ce19083c1072a0b349de88071a3a18ac0798b01083a4a4454386170ba1072e9da826f06420edc1e0836306ce072c9ba8de7039a22d46788c4f19322b7c63592cf16a917a626b8bca839709bc19093b507820d8c1ca836706920b349c48de7039a22d4379886f07b617a42c881cb0b9a3d122e8ce550ba22f7a5c9c26f06420d8c1b38349276a0f0406d92e31726117c23193bd100e2e7475292910af614cc68e4b9d872a0b342a6930517be185c1ed4b9381b64b8c5c0c2cd0ac929fe3d58a7e96e33fd47948e7d1fc916ee5928bc50b762f225a6cd79175d2d1601b8c46965f15ec709858095cb14d45554ab7859a1344574499393262eca0abcc2915ca055c55b4b158c7a0962588c5b90bae14cc21b4b018a7a19143658712945f18b46c541d9945e194a071c1d901c607024ccc61324a62662573c1bb1e0d269e25e8ce484ff269c13f4aa78bc610c2552d08b238a142c8de4a9f8b8617045974a7580e209c2534c7790efe2a4251fd1a7235a141c8d14a05847601c401849f39ae229a4243497b8c5e4b824a3c02f189125063168e1892573d847ca8f77060a3dca17ec2fd17d9236601787551a811d463a88bb490df2d6c2688b548fa7061c5334799859a1e62215ce01057e1a9421547c58c46499a3ccd2e50ac91be63d187991ac91ba68eb90950356408234bcaa7074a0e8c5c0450f8d06184c70c8c6889f718ac70c40f381e613ea095cf7109a204aa27dcda11b561f12241c4830b8e2502275c8cb282a14ba111c22504451146322843287c3069c51e4389819a074446c43158cf619e434b86ce8407114422940f3a4a6184c6c5871313fd025e07980c706c60d6c1b38203062a18a43bf87790dd60b44232845f07aa1a7c04b85f6870f10742a8431581e60d9c0b0830704061e2c1db836304da119422f8fbb0af60ca4298865e842324ac7f5420381e61a0a099ca3f09b62dc2079c0f30cf6117c23286b104de09b43548435018e04cc21187090a6214dc4bd8cbf0002523c18a86eb140a0e1a099c367183503ce1b3948b08ca153422f826f05961aa41a4843506b64c4417280f328720c1c2bd841d133e14dc58d83c7044a050c099850109fa2a9401c87bf255a0f8441888950fba08441c480ab098a)))) (q (q (ReplayFast.packedGroup 6 0x12f450e42bd896a0af425b436b856609c21b4c06505a10d4e138847b00c90b863e682dc85bf0b345438bdf06a2395206ec2cd01b90b7611583e685af08447f242b1807e0a74a35415f8cd6057a13cc27910550a4687d8c8d22c50a2610e8918841b1ef4346839f0e92083438c89b4841b1d243de942d11fa247c357871f0ee103a630c869f01d1027e106809e848b1cbc2be42378d6e1a4211ac78507ee522c6b9866702e219920edc323063601240eb812282e318a408185e082b329342698c988233291c75240d781ae49ea081c6690ea503ee28f86c48177094c700407d82b205ac451807e801f49644179279106e1fcc310803910621f74a2e883510ee217422a804d051203240ed800f0c6a17d431b8639017601ec03e80f501fe040c07d82d100ee09b46c3903f07ae408c6c88167064a0d4c16e82df0e460dac08c9391250e0dd480440bb801a015c16f82e1064a0dac1339391227e0a747fc400f88aa0a2406481db24b220bc93c88370fe6188401c88310fba517444f885d009a142432882350d5a1aac14882451ce201fc007800d00b2016c15883c906d64e4411b82df0d6a1aec35f88e90f2e232c442852f02e20a74256917f227e4de41bd917b0c92094c606817b017618ac23f934282e3213c1e48ff9054609b41b9868f02e2205a11bc3c9046e0b5c9fd86fd105621c43a7879685630b6c17083cb27f61bf435f93d485130e54150829b20124e4442680a7030e028c8238b930ff22d4211ac4550192076c11a84550c4200e402692590a1220bc41b883124f21fcc44f87dd28ba1944355829100fe0a2413a900922fe44fc256826d04a645ec8b58e0102e611648c34291a4b220bc93c88370fe6188401c88310fba517422a80f501fe135403b826d052240fc7a28253207611647004289a4b220dc3f9882f10ba1884738807f001a016416d82b110da4fea11ac45501921884026827327220dac92c8509105e20dc418885d0fe61f7432886ab055a2154429886b10960a8c07f8d9300fe00349fd82da83b7196c3e980a70c5647bc3fc91e28193115431080c90f3e39f2064c25108aa188403b80f51cf901de16883e304e1013603b90f703b645048d08621009a3dd401c845500ba032480880ff1b2608e46c2890d0fd6465c14e82a10d5249a48af91951b3202ec31582a50c020b42064c289210a01dc87b91a103b6450431e8f7508aa1884064919506d21aa43288b7911ee0a9441c88ad053608d21b4d1a11eea01dc87b81db228201741b482a50b0649a4a234369a3423dd4144908500ee43dc0ed84550192465402682d127be09c48af836905360584301428980ee43dc8d081db22823dd422a805d0c4251fc31e92590b121424417883102da49a43ee93db0ca233dc37e86ad11ad057e3158680809b46840269199087a076c8a080f500ee43dc3108288809b46841fe919702be01447ba845500990ff607a81db2282468403b90f70c42111c144ce7d1ee9057e8d0815f08aa3dd2026c07721ee42140ed9141234218847358f7500ba51fc026919082bf057c8ce84590811057e07a81db2282468431e807721ee18847358f750072017403d87f511ee194c142871502be464211cc49d01fe22ba11ad3df22bd076e8d082350566457c152807721ee18847ba826d23220b04161825b047240440ed829d08d220bc41888430fba0a242f984550ca61c545254239846a3dd41369191058608e4842807701920c6a11cc16b04720664066435d84da0c7a11acf75046a40448d0807721ee496441b87f3113e09b48c8831b07fa0d7407a8f312332094c7008445086a46740b9807e86bb0d74168444580ee43dc8d0862104a6380421a845916e10ff68d0807721ee496441887dd106e227c11a90110c421aa494d919d01fe3cc48cc8455095a094c7008459232d0d761de82cb0d0508d603b823504da0c6a153c7070ce508e603b90f70086188492c8fa9106e00343f9845500f908d61368077063e03260ea8e6b0191053e1ae814e83b70224043919b0e86457a0e5c26f0da50516137812584d2044635e806480ef01dc80881451eea01dc808826f02220c74092804b254e466c0e582692282464412191a0839712542d2919e824b09a403b901104de044418e9191228204240838f75234205147358243093604948cf41119eea01dc8088111028b4ef48cb411191aa09bc8c8816b00ee4044087919f0096051434182cd254e04420a2c8d504de46440b580772022043c8cf804b07824c84088d19b0222113c8d04111892a146c01b83fd0289043e0e581da80ef09bc8c889bb22be01dc14f919511aa3dd40b580ff2342115403f87f511421af48cb849d081902ee3c5868280ef09bc8c88239017609a47ba91a12282043c46a811105a20a946cc88410fe603fc03b4111877a1a0a087c26f232218b405582391eea46841349141021e465c6fe831c821f090c9638444817708e44dd915f04de4644734826905920b0c7ba91a1228202ec18e8dfd232e127412140bb80ba00d407a8087046a0e5446a816b00ee25545518a9915261fac3f782a70fae1fec08781110176085c423936a8473220c4dd80ab0c5a09bc11c824d04d224ba441c2cb059a18b4137823911063dd457e80ff0cd6286c249919a91070b341379191110603fc7ba4a4b81fe220a4ddc66d0c5a) (ReplayFast.packedGroup 6 0x1e5e00483d107a60f3c6948d251a3e0fbca1b83011a460c9c1b68b8a8eef187c4984771847237ca236c46d06ea05a23a9c241054231723a7c629117a25242f0473d8a62525a398cc9915be159c6bd47238a3e188c5ff4079889201e2049c3ed01264a2a370c55915ad1006200889b0fba227447786e10bea4bea167c44f075d06b616781ad035640b2167c9c523f9094e12982cf0a3a14149194719842e4aea250c59113ea143428d923c892f128424b43f18f8a0fc2287c4550889110e221805f0a1d1c5e4ba88b907111b567e390a5088a41ba369c2cd14311b16371934f112d10fe21f8c528d7f30ac0d88c528d5722d42a44373818606f449a88b880c7017c031412b82560b341b9460380861c5ca218731106d061e4a5860281d31e1c0c3402b805603a2262c3750989009601286aa83f70dd40fd44858b82121215ac66d0569160e16685828d771e8c6e044898f56122235ac2411961121e2438a9a8d5f014c5cd41a3805e068a356c5710eed052611381488d57005c5a9469b805e3462348c7cb18b114462888d7c8cff0b342c19289266219fa347c7ad15fd18de7ec80852029186e3c387852145180e38385e482cb0d9c0b24485843e159c55440a189160284242460189a2269a21fc4c718a110f621e91c3087e3e0a21ec43d08aa3dea2f9cd490be6003c282904e8be7140c28e8fc88b4b140c7a145979d9a165c83585052259165e281851d20c916561d18c968b0719b434192531c3218b42ca88070b0609c41618e29122a008467c82668b2b0b0c9ef45838b06514c25f42b78ebe26242bf41e18cda514c0f04187a8a624f436482b7030d160e3148e188afb0b2452482cb09b632722b9cc5d01160a7c6e545458c56057c4e944c39fd2439414f8f4c897b135c5e944b7955a130c26b8cec850f18ac14344ad93da136c57443c98f7e1f1c63b4253859e2db2064c44f0c3e0f22007c00f2162094c064862d1e9609a413790cd20ee425c121848f0d0219ac85c447d969e0332215c02724e90326835800f216210ac7a280c9001e42c4129849b0d062a2486540c99e9612b4866400f9e96094c007815f2171003e86686bd20d6003c45688370ffa4ef47e8846708f9003e86686bd20d603249de8fd104a60a74150907f214e19b41598d21001d018e044803501fe018c58c428588ae0a14980827c895b09bc13680c920d50f264b0800b0b2d094e1298fd11e96433425680c920d609bc1e444ad84a63f4416290cd1e96115435986b104d209b48358621095a42cc3248d9124b220dc44f8cfd1e96043c865831f11fe18ac858849b120112b68668f4b08aa094c7e886a9293223c493c8d6f0946129425b425384a641ac8668f4b006a0b34354845501fe12b483b805d0c7a01ec3f587f524d223dc12c865504de0b2c192871513d2425a256c4bd04a743347a586a9019203fc53b90b30c92094a215c4472199094e866825308aa3d2a129c42b0156090414e82a120fe429c15990cd10163d2c1298c39001d10ae3108dc308d220dc3fe889f095a42c4215847d815642e461a847d01fe3d2a215c62b047619ac0af86850d621c2421544d5864e013212bc4550c4200e402e8d8509aa3922064c03908aa41dc31e8621048201742a28fd101fe24346c2807b0d520a843f5926904ae0a940644545a0ee15149de90b08a8b11547a2805d0c7a14d412b82a504723f4422a86210936432c9ef810f20fe429c14d87e91b0a135641884d50ae514d602e86210072115442092690fe6227c478807b1202135420b44bd84d241aa25bd46d217111fe07f8bbe88eb2c8405983991429111607f8c46885b463482d829d227110ae3e582cd018e4d0c03884e70d322e0c16288c6883307fc0fb81de87f74abc47f8c5e80c749f493c805f094a018c20c439f9c021a94216842a86d3344c700834086174d0c1a04125824a080215fc031000e1a1c30d8544824b06f40eb82ff06220c5c063862d024a261c162826916e60afc23a8d1512a5049602492a70c5a4ef4092813f06160c4418b80c704d21cfc032836902c2272c71a89c70c61093e4d78a26824b04fc0e481bd018e0dd4024824f006204949de839e86d30c2c9de8368867f057419f439f800e45cc986424f83920dd427486bd024a45cc6128580824b0c2c127812505a10e3e3e78bb6849f06f417f8311062e0c2c024824f018e07241ba898701fa1a1c1cf838f027e00c439e83fb0cae11d415f44098812259c8ec44098812473428391b68813493c28191b287f7031c1ba81bd03920124127898701fa1a1c2bd43cb95822a5a1cfc9650af5093e06389870136093c3d2839e849f026c0638987049e0e7e13482be849f026c01081c906ea06f4063898701fa0bfc18583170f561e7415d869b07f60d042ca824f0a6a1b5454f437586ea075c60a437581564ef40468001073e0dd400483cb04de50ec07a84091a863c447308e871e1a11241824409801210242228d4b1e2a126c12144458012188c28c84451a46351c2238304888b245c004440980123a3c6928e8b0a3229ba1e5c39f2876002412883cb07fb0c1c13843cb86ea1ea43d0878d27690e7e1cf800904a20f269de8064873f1e843d78375073e1ce400182cd277a025c45a439f859a4ef41b380970b010dd618b837486f74ef404b4375861e52ca1b9cbc309a6)) (q (ReplayFast.packedGroup 6 0x11060008bd4883700043844417800227fa1fdc00116610fa60008ce087ab000439943d380022fca1e8c001172d0f3e0008a7e819f000406741bf800206fa1bac00114110dbe000873686db000449e4151800205421afc00113410c8600088b8800f000400343138002178a0cbc001032d0c1600085e085fb00042de419d8002067217cc0010b710bce000852485b7000427442bd800211e215ac0010881083e000820e82530004094411b8002046a07ec00101f90ac60008aae853300045004281850225ac402428189b2201213fc51104fe05ac98540e98a3603a213cc44b0cc109de14c8276818308740604277910e0a044c942578f1e1592121c21319dd08e60008d0f02e22672118ccf7104e086616986d7011d082e2c180cc840f36442a3934283c30bf41e1412f886a276a047c08f064103ee9e880a7057903a628c800e81473cec0518fc7277a028c7e390a521320fa430f80e904de09b482f906f046218f409782570936123c29a90a3213a366433582a507ee2b6c9ef800f213e41ec1af86b704f103a684c90a5089e03ec0748f4520bd03ee84390990076429422780a31f8e429424d848f2146427433583f715b6003c84f871f0d6e141c92f40e984de09a4843824320dd028e051905f214a09a4837805d04de421c01a845501fe01ec3f587f524d223dc63286dd064e003c1809080814707848528621048202ac22a80ff0146003c074907b12b20a7407d8bad095620c40af906f0fba1aa413686550e3e421a074c0a3001e429422a81e1006a02ac0748bad09f6029c35482b30da903a6051800f214a11540f0862b01d24274031909b1c320ad48528455006a02ac35486b30d624b9c36a93430566192413681f987f63642074cdbd02bd028e07f90a508aa07843158621048200d405580e912b2028c84d895100c61aa40af909c81d302ac24f8bad0c360a1a051c001214a028c837890d0d521be453380e90efe178c11e40a38cda00bc7148649122a028c30c8b371a0d07868529099089e05a624e8f4482a7132c769412f9e76103445088390496092208ac001097d02fe4938b3f0d6a125c4ae40ad83fa02b2049ca070b5a221a046c3cd11d5022e3008ec880ef1c7c3f84053825e281200fc0010f0a19f2001c93709e10006000800326e9005635b81150cc6024a004c67115762c12001c003277a0002001c4350012022c968800328761aa46c180151afe354a00ac0150001000e968943b00120004128800304e20056029808c8007022c07f80350012017421a807b0fde1fec3f5927900024b4431586a9018e081c3d7826f002a000c23180770cd60a1c93d80191c1a490420f8775003e2afa03bd45301fe00d4004807718063bac7228493056101dea2980ff006a00246f98dcb1bc6111404384931bee02fc184829f18b90056a29808b086a000400487b30416116425d8077002a24343108ddf0836378a046d3490001022e000808b1a164b4422c80031a8e10d41e983cf28a6347ca1d86a9011a23dc41c80fb1a2e09bc5a18add1a4903ee310829d08d1023600484170caa18843928d1704de3492045cd0b28a634c468f820b0f6612ec21a800905e634d403bc0010c564a8470640159db6360c7758e4501fe1372009c2191c7212a2000c0771a8e03ec046808b002a01dc00980011a2e344410381f907aa07841848d1f1a960a742238d9681f7022c1838012811b005403b816906ea342a045c015296501e630f9292802b01dc009800104de34941888d1100120c4c17c8d4b1a46147c00a407780ee072c03c943b01564b4203cc01300ee072ca1d826f000202340458d831cca3a2c1ba83131b7e3c540b58078811703d4137800900ba00ec22781d900f61fac3fa92691142319400483130622022c26a8e8e811703ec38f8d9e80ef0004009800900ee0234236816906ea360c6c48d5f089e0c141838d6280ef0dbc004805d000200ec00982510116113c03b80f500f61fd44508271060e0c247388d8d01f637da03bc00106de004c0458153001209441ea807682a70024227863d00761aa4167890d0ca202d447b8839115a2772045c7710011004e0a994530026000400484490472022c0b483751b06359c6ad829b04ae021211cc001001208e413b80ff093a03246f94013a8a6351c0a98001291e34a468b8d1f0536392441b889f00260dd43bb8d0a8027054c68b8d2928a6347c6a3836f000205a46888013001218f4a1d86a90a7509de05587530ae5054e000800907a20f4c1e7945304de072ca1d80f502a609dc6a38d291a4a347c30f863d053e02346858d2306ea0c9c1b68d1118222ad4089844706a20b6c433865284ef000413781cb287603d40a9945307d20024119803b00ba12547458e2b1cde113c2f5829f04ee01ec0468d630fd6392c1ba8edf0fad1256000945304de072ca1d80f5099e00240a983d3079e219424a84d1048512567548e45053e02346c183750929133e0048715286e0c5c18081d9092a3a2a0ecc05d0076187c31e844f03b1125600483d107a63aa424a8e4482a7514c316800907a20f4c1e7879702a63aa47228e8b07de50dc18b8301092b36fc732816b064e133a0a9c00900ba00ec1f4823307a60f3c30f863d089e054c4b0807b0fd61fd4340861311ee1964335865310561c5436c83ef1d1e39ec33284951d0d) (q (ReplayFast.packedGroup 6 0x118c207841d08750fbe2148a0303e22da439a811483e30f9c5b38db509b6280c2018b49150a0f9c5b383ef166a0d2c48884d716aa223c465814b16d2069c1f9820303e2193c231828b081e10ee9be8b6283e315d45b08b630a0a07c2214c3e709b62d9a1f7c3ef08070f9c5b382c907fb136c50143ef96922da45428b6116f6221c5478b6a87cf0b2c5b4836707ce2d245b4896d110e1a545b583a511c50f9e1f38b5f0d320b345018b69150a156c26c8b63107a2d521f3c2cd0992280a1edc98905f10f1610e83511906224c9618571082617b21ddd18b20b20a7489b43318c3a180a179c2d906de2c5c1384111822209c2144c2f3011d02360468a12833b067423c853305110b6e2db85c914f50a263ad811a84ff0f142bf42298c46100a101cc1f0c0906564438bc504362eaa0a4c5370929041e13882c5162d03962a687e1116902fe3bc877f0142046c0cb86291b1502a67dd8630814302843c38785015202fc92887ab10b22cf205fc0a90f0e1e1440a40a981421b0c3c3802f0f0a1bbc05481c9037a012405f8107064200042d692530e2502fe0548049017e2acc05086c30f0e00bc31494c1198902a605f80a9032a02a43c3878512d202fc3d5877f044e1102054c1490592052405f8ab30f560aa405080a90dee1bbc36b80e5069228a4543828917bd03963c381490f0a10ec05f87ab0186031431480a11c3229e44bf86c30dde008c55982a90f0e00bc3bc877f0f0a4ef407282f30a9e15ec543827f011503961548ac704d2039419f83bb0929052605086291c321e1c3c2897f12d21b0c3bf814905a20fbc54f898504b60cc20a4c22907ce0b6c49d80970b0d02fe36187ab0f0e00bc3c28d2b108a4b1433586450e1a4e8c34e81e4815302843618787005e18a43c286ef1c32080c32292c50292079418b935f015202fc21483bb884a095a05fc1bb017e04b2054d251015207940178bba82931b0c3c3802f0c52028470c87850dde2a3445a87110a8210940a4837b098a0cc44e58969153d05260838148866313143a6831884071e143c382310a9a1bbc22e88b481431b0c3d58787005e18a433c84970ebe1e1c0178679059a18a43bc87850dde15ec050802f1a56265c10181f71a59028616680a11236118c2cf4231a77a37f40f2420fa5c611c20cad4c10cb906460b0858081d314342c884a101d2430a0c4c54d0e7e22d20acc15902ef13345954055850e117c232845b1c2251b2010c6b10cf60b34063866b082e26243be83fb09d21e1c3c58767058a05dc28d8d91092a114c0108481032216ac38d80cd07fa01549ba8cb50aee150c67881cd1931015606680c7084206544c0803300aa1164546825301260622010c66b059a122c00c802124f6159404b806482ef105c3c5866b02ee1b2c22984bb03fe4a444fc4177859a031c335867b0efa1e2c2748417041e26241fd81770142080c25d81ff252212fc23c801b298249ec0e5831f012e091445a81cd19e217440ac420f93120fec10786cd09e61d2c2d580a082ef18a4997408d8f7e279c2b8821f02960d3c118808d11be2b5c0bb8a270662221c6b08a1e86630efc1148997144216cc50f41778dfa1782046c2310dfa0d3c0a587bf0ae2087c408886b122605dc67b872702620b4c36b808f077a0eec1d882cb0582289c4438a1514462844368874925860232118c6fd069e052c3df8571043e285c32c823107b620444358913018205dc67b8331104e330c02e80370d72147430e86e31216115463043db942e223c2c94231869e052c2b883db267a18541ca88df026221ac48982308cb31bf41a7821f0bc31d1c50f432d865a0b34799448796ba2d6222dc2cd018e19641b3845b0dce19e43bc85e088b70d9c32c8629059a031c3318d0f117a1c0438187050cd64ef422d8465090d116e22d82568cc7196431487cf0e560bf434246618f9e1cb417e87350c520b3406386e712920fa232cd3bd0cb20b143e782cd04da0de45db465986ce0192328c66b157a4a9a2cdc7850d050af615e84bf262e14cc2cd811a8803188c200461b81ce05249e046198f4e23145fd46018d06184c37783c11ad515be341844b0ce5155e2b78557161117de207937c8bd73de40428f5089ff028c27f8ac88a0722fc0cb4471a7a20b4202fc4a500bd0f5e34c883c824f0b0c2384031844e2eec4d9808f024e00c21cbc3d717420e8c1cb44a795b20542238cc07059a1344605405f9ade017c23843ef818e0b4434f84a685770aec16842538a06094c77f800e868f0fbc1a389e887fb0c441fe425f8d46097a2d2c8db001e16947a3450384a62db400785032175059e0b3816b10310dce3c38510800300041b945e380021c5a2f0c0010e9d0afe00082be89ef000427b409f8002027a06bc00101ad16f600089de846b000411a4171800205c22dcc001165916b600089fa8ae700046db40e38002038a2b2c001154d157e00089988a8f0004588453b800229a229ac0010bed14960008b40871300041c4451b80022b4a288c001185913a60008b8489bb000433e44d580022482267c0010abd12fe0008990838300040e044ab80022cca254c0011b59125e000869089130004244449580022a4223cc0011749049e000812682b700040ad414980020522236c0010df111a60008aaa838700040e1444f800234f2225c0011ad1) (ReplayFast.packedGroup 6 0x380493a84a31da6471c33584af0d0a1d7c20b407b867e119c22a833d068a01ec9de91b517620ebc20684cb113249a493e8d991da60a949ef9166868b00ec1a2407b867e0cf423387d900f64c6c5d8407b80ba115403d833d0fea22842068345a77a46d219ed4b108aa017419e433f84a209c422a91c700ba1f6419d833da03a00d407f807b0fea22843bb86bd23690cee0258650863b4ef423241df9776077a09ac715128629b436d84c91991018e07a812b05be01643748135063a06ac05c91c92382018c7c0431da032405c02f8f20849f0e9427084d3049d0c2e22c937485b70e5c5a5428d84e20b0c105422f8d2e144a105d3430a7a081a0fdc6830b361e2c0b040df81be07ec8ab8ff722a6018c7b241fb989a44dc7f3850f1eb5037e82b8fbd2456037c91141b9a21a451c8fe902b1f22308c01f8c0282732c743af813882a72cfc10a80ff05b5047e194856b14f9021634385e280b302147e28059277a4222042cf39212a03fc02c9089150618ac042905d04e218840a98a772116065484684930bf2047c83c82c50d621acc5919390832b1924315866b032a06e445f8d9082a7016484486a9023e124c0af908c823f021482e862100b2422431585f91c3241e2042c0590d7a422202ccf390892425430f811f03f601647e280ff0415016684a861f1e7211240fd8901113249f4934811f0c5a016402580850ca2082c83c81532119082e1348bbf20d907ee08f849d045e3f1208fc0590d52047c24d86831512424a08fd05d1b1e3ce2042cf3927be14a41528d9920d90166042907900b23f141fc852900ca047c247849b04161a0c846848d2125047e02c8fc5010a41e4294906d023e4252042c0591f8a07ec82e80850536421c0878f392126112424d8f44810b07ec02c8fc520ba3ce422480851e72112482e83f9091e126c84690930cd62b6c1fb89731d8907ee0fd8f38845f012c11741fb80b23f1402581fb045f123c846862d0ca107ee84a803b059e09a4836405980b242520cfc0870c4e0a7437f40599b3a3ce4223861f01fe1ddc44d87dd11421fd424e86551b262f44005805900b615c430a821f0eda067c649411f9e72047c16741f18d6600820e3cd4f094a22c4453405f88aa017a023c0410076011c78d41c1897a0cb20dcc62b02be040c0cb4195858a057a08bd2af0866191418540cb8c3a24b2004c4c9001100ae1a4811700560b3406386948057045c377834913960a9c33987030e02059c0f783c1031635ac316824d04d2063c01580cb0aa5062e1e0818b14f20a341b5418f8c5a250454f4167844e045c1a486ef0e7e153432b89650f924a3c15389cb078241d46a0858309aa16c453c82a902ce1d745438bdf0696204c98e416789a22a1c5ef84c7069630ba0aec6ef239d045e1e0811702ce05741a489cb195211847dd8a3082bb057408b80c702ce1f2c358877b0cf219ec5c1415d8692272c0b3811702ba0b443588aeb022105760508585058a09ec0ae40a18142266a0aec9d91a1a07d4102925b03f625fa08bc16706920f0405f811702ba113c19e818e82bb0f0401782271186266c2c28cdd03ca050434d4117817e0f040b38349022e06544cd815d068906560b38349022e160c05f83c1005e089c227819503720cec0e089b724aa2a220e0c02f049a1f920dcc02f063a0c6c0a0862d125d06560e280c5018624d4190418f84d233f44db81c082bb00bc0ae8cea82ff098419f41678692272c0b3817b90ca134454a41678692272c1668adc81f31704578406980d20b3453685c3014901a6052816700d203e403486a9129e104c1b3869481f3170c668406980d2059c0528213059a0b2c0bd8a61179a321405883a307b2224c961881f100606e407c891d02da4cf20bdc2cb0d52253c1b38695059a033405285df0c32407c0ca80b107c101a60b380a505960b141a493b10d320534354894f059a05fc3f686951ae610444c5823900d21e8c0e38a3d17f22eac4bc817b02fa3114138818f0721071e1a583a7114a30c45168b91112604dc0588e2c82ff0d24109814d0d52253c16681f1190a298460483c701aa2f3405883a306c205ec0bf817d19b2316c1718cf90ec60e4c0e38cdf01f6137c45287bb081e223c7d388cb02e614aa0f8c6990f9e2dec383899d0e8235cc0b84167814a07c41a8822f029a0b2c38a8bab01621fb410982c508222fe41e680d5078a1fdc40083f3123a059c1f7860887e702941e280d5079a02c44bc8361190e0fbe2fd8382878b05fc0be8c81188a0b8c52b4361a76e2092117c2cd059628f20f8c715014a053429082cb03e2190c428840f0a5e233c44a871918f907c62b080a50426203c40888c9111e237ca06852f0e32137c207926f045e2b5c0ff8c870b624a4424140a586c22d2454281f1014a2d8c2768b6086c34bf426d83c4814b0d845aa84d9014a0b3450143c585962d9a1b0c1f106c2280c1e28b49150a0d442b884db034e13245b38b5f083a246c1f983ef16690fce20e86990e22312c30b84130b421f2c08d43ef86c2280c1e28b4903e22a142c9888f12260d442b881a70296209c8f3851d16c10f1616583c487cf16842dc43c596ce0ff41b0c1f1059a2d9c3de8a8504060a2c1648b4901b60f120f8cdb5150a07c41a483e716ce2da42018b491222135c4478b550406232c1f78361166a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e7a684c305360a848034037a05a187480986d711ea00dc7ed831b05a63c8c0b98457082a00e428494210b1220dc41a883106ae18e402d87f310ee1f7403f835525360884199942b26d100de0c78f230146404c816861d006e067a0c7d01305fe4034791902d08ae063c936409190ba49a41938091001a2c520cfc28524d906560b6851708ae0cc20c7c1730e420c9c1aa887310f221743f9928304f9062e38f8ce683130b6c5d0417b8e3e10020b1c82310ae0aba093cd0103b903f69da8dfd012d02d6008808501fa1e043c280b5024e2c341a682cb0b0d049e6fe801100561e043bd8785039a148c1898581251e23ec09740b5824e0b2c0428586816702cc05a8886824f004404280fd0f1600bc093869513c1049e008802b010a033407e878b0f021e14929861305a2049c947834d068e0c8c23d82691282063c21c86a51bb1049e04280110056033407e878b0f0a049c38a937515120b44152861300561d9c1348941031e0e7c0ff852325fe064c59d80a30b1e1b9481241278f161e142af8a2f0645032e0b580ca81fb1e2c017877b01fa19ec33c850281fb02143c5878501fa05842c340fd8f0a0a9a06bc6b10d9d03464f284d7167502de26d8cb8810b013c05b87850e7e0214335804f0c1e17fc3c5802f13a6095a042c0110f160b843c280d10c5a113c042831b067209c2068c0110f160b84017844f117e0212027c2cd009e1e2c17080110f0a1cfc62b8d8b18ae1e2c01782f9010a1c2c06e82de810b0b340bd404f859a00440b3878b005e1e042eb9253009e4ef4315815f1da2201c1d6854701ad013e16692530c26160c3bd878b171e00440b385d7005e1e043c2845f009e201c042857b054e35ac31689d101ba19ac219802310750216166801102ce14dc4b882f905860342027c45f009e14dc227404f859a00440b3892918421dec3c087850af6195c33989f702c619ac23b83208083206c33b83a30265004602087850022012e0c4805e80831e14008873f00be0acc309878b005e1e043bd8161151a11942318c5703521af4146853480231e043c28b1f00961e2c017804f002215ec02080c501860212020c78b005e0acc309804f009600442bd81a905861a9c1fa82f91bfa32ba008c04b009e089c2e98041033e1e2c3c087850ece195c33982a7251e12a426a82a900224ef40e287d508bd013e02585d313960104159819f0f161e043bd87850ece058416886570ce64a3c254801106f253040e281d102c603f41c4824d15c9004681080112035012e0258dfd0d7a2a22025c7850082012c81190210ece4054027901b0d6e141c30e86c51e41013e0258041202a02dc159819f0f161e043c28127009e0582093d0132046195c94782bd09e6016480580450e45013e2eb85990f16010402590130b060b841c5883f0705012e15986130f021e149de892900964c1c9478b2e80971e2c3c282b324a6308401785d703b618b4025833b148501063c0878500824a3c2c087850f16067c159878100824a3c0c582ed005e184c0d48195054a049c02780ab100e07640af8ed10a8d076659789728353037420e8e16832b062c3c2878b033e0acc3c08041251e0bb405586a705f214cc29b880712de057c22f404f8b061dec3c58b8f0bae00bc3c0878511f6139406d844f05160af43888e0d1ad6013c4f8418b8f0a1e04020928f01560acc3c5818b044e2c7c16183f51bfa4b9422f86a70a6e0be20c5c2b30f161e140c8404180821e142bd82a70566494c0ca8583128207bc0c58600832b1e1415385d313961c5405582b30f1629e430086bd03b206a40ca41d98c2607bc2a9818e835318b430984ef005e03d406e808b147e30f414f826922d2458c0ec913a816f1e043c28b1e808315ec3c28657033e1e2c3c08767035237f415e80b7235a469c51f91a30d6e01041f840b78f021e142bd865703520af415980b701261a4c11d80a5016a1344505423b816202e452d8a5f13de053474c40b79bfa02ac0cf878b0f0a1d9c2c182e1016e065405c8d3b053e3d048b1850722c902de05580a5110e02dc69d829f22c6459435b823a83531e1438a82b3033e1e2c3b38059064618b435e8681063a19ac0d4883301490c768d686e523450bb60b08192825b06ec09680b50ee905260a4845e8023408c30e86b700223f6435e90151e42141c3624011a046090400883231bfa4052159c2b30cf219ec3c5802f0ef6065c3af86950af50ace02f86790cf61e2c017877b032e1d7c34a8a8c8477141c1f8419f886a4dd460041958f0a195c3e4877b05b21e2c3bd8583171e1e141668613005e35ac31680dd02550556340862d1ad5045e55b8ade80f71a0c383844b054d017e7bf91d300f6451418e901d01fe017c2328463022e459c0aa8b0b191a09a488041558476065208bc6490fb208f43368071056624546c882ed022e1044340405f863a407407f80351e3e01ec8a28269220218840aa91670e860dac2c191c71432017c65591bf10162e9a0aad01d01fe067c0aa829d236a2c2c4d48a18863b3c7c03d91450fb209a4294910122ce0c749c491b5067a46a414d8c671762126c3358651156647443428681002e16743e586b115d6041a19ec07b228a1f6413491010c420c749c491b5007214a48b3823b021e474424d840d1132228444d927924fa1fd43ee945d237e) (ReplayFast.packedGroup 6 0x4d605c82cd014a37fc2e18b0282170ad496240b9815e095c2d885870d3202e43ab93cf021605642e185bf017e0292085c7cb00421e3205cc0b909b2134c65085c1193102e605c85c5099a295205cca630b822962057c0b9059a02bc26684d70f2102e605784cd09b229742d98a58815f02bc64d85b3193102be26984d10b6a293c1668cb6813702cc51280b9141900c60578af700622bec0cf8ad1013602949fb83a7263a135c543854d15be118c20e87a6813700c457d819f15a2026c09a8273033e2b440578af7146e136c44689ef150e212c11380e7021602ac1518a9c826b05bc1138135015e2bdc26392e515dd04d6055819f044a2b440188afb015e2bdc09a8ab1153a0e94424828f158a223447c93eb15ea0ed47204135858605ba018c03115be02bc26b8af6806302bc57b813502b62be454e80af15ee067c5688031014a22cc44992c306ca2bc20cfc0af05923532018c19f006106060c0861a833f1b5c015815b15f202bc06d8bfb05922b441128919150e1bec1458af28063256c1e080db033e089c07392e51502031406189a30061067e0578a8682b7056c0b782c915a205bc05280af12b62a7430981dd01ba315c2a6933b15e105be0578d4c82b71bbc01587c9015e256c578917307822b4483a8af50b66069c3d3815b1a9904d626d89ee81f301a404b40af859603e41a480af15a22bc430c813515f6170404d931c826b03e41a480af0c322bc4568802b014a4cec54e40f9815e0b344f7895b026a132457780f900d2025c02f869519e903e6568813501f2069a09acbfb0f4e02bc16689ef09920f5c57740f981f22bea057c2cd13de136456f409b874a2a72034c06901361acc31586a9129e02bc34a86851a8a19a493d86bd002e041a057c36700d301a404d93750d661ac431582cb058a04d41378dfd24f64c6c00c801b109a06ac0578685291635cc1ad808f035a03649ca852701a6373c59f816e815f0b34162862b24f60064426803300364c6c6fe826d04de0b2c21a86a9129e1acc3588679095611e405783d3035902be3ac93ef015e016c195819f189a3f6c0cf8f411fd63f0c2858fe28373196c2878fda835b0d6c35741ab81364dd4162862b24f600644268033263637f409a826d04de0b2c03484350d661ac435482b50cca0bdc37a8231266202941c180a30b5e06e40d681ab033731347f841358d7a026c03486b30d6204d415a935f0c5611cc65f8779033609c209ac0691bfa0c8a06fc6b1032e192c081406981360b349ba80691ae6522c31582cb0d52253c0b68bef032e1bdc0ec86bd04e20d241ad83670e260e1c0308b1b044a2fec09a891880d3026c16586a9129e4dd40b682cd0c562fbc0cb81d90d661ac433c878b0f0e0fec4c48dfd24f64c6c35e801b006611e4138834900d20c2c129822514b2334463e8ccb15e2091c95d40698d7a249421a82cd0d520f0406f85bb033e17cc665806915e1067e05280b1012627bc51e8a6109da296a0b6c2cd0c562fbc0cb86b30d620b2c162816d09d22a2a0b6c64704d218ac5f78e7f02da37f4231927b002e099c179833906e60d720b6d48b0c561a1413481d917de0c2c6c8820b00e20b6419c837d250224ec0ff81f717ee2eec0ef866506b9049e1f18b38815f2eac5e68bc7178a13b454e409b8c56101c31593610136031c315815f0c2602bc1c38a30815f05b427d809b015e1a0c929862b1b161e1c20b81270c261c4c231819f03b70ef4168419fa5b6303a0b6c0af02da057c31592530c261a0c04d80c7033e02fc05280cd047e28c41c387a6833f23640b0416d8c56362c9298683015e026c27d878505f2101c0fd81278e7e1c141b1812708c502be04d80c70c56057c18586131381026e27d862b05924ed43098d8b0d02057c154866902da4ef41858dfd100e42f4052819f04da04541b782f70f0e1a8405784350706026c593419f82da37f49da93bd100e42f4052862b0d0219a40af8d8b010a018e18593bd05520b0c1648a871ede49ec35e8063002e1f24179416d8c56057c6c582a9276a076c0428dfd150e067c02f805902da179c7c0419f92ee067a0eecaf7098e2bba0edd3b502be18ac6c582a90592045417b80bf0f0e4d7c33f80a50706028c04dca87026e022a014c0290136138a004c00913d1073e33688d3052504862fe860704ca0482023c7a305f60d0a01fc047103a3d5401a8fdc807b00f4021803f1f9900f67f3803d20d104263638b86813b388c0218bf480db069c63c4055821e20a46ab89ad00da0b34359802100aa02740748158813b01b4359802100aa116c2c0406d935a027422f866b0d02027462b86130d0607446ab882928da2acc08784b1095e107420b8109298203340e783b903860efc0368fba8213105c3be8783021e04242bd82b10e5e2dd468d9290813b26b46ab8829021e076c04e80e9195a134464c409d8d061df4309925328da2acc08781dd03e212cc04e81fd03ea0a642d5409da8da12cc3c18ab3013a070c06681090912152c2bc41f1841e4b8c1df80cc83bb51b494e8b6f095e070c20b8c2113ad076e0ec85fd28da10d40e68523253a2dbc25781c3019a3084166812f0d0614dc20b41d98cd61a140f8868083a318b419d41c5885e15d4219405398be014c6ae419f859a2a1c4a2835105922f7a0c7c5871236167a03fc58100bd)) (q (ReplayFast.packedGroup 6 0x27340da8cd1058a05940e586951ae608e43838a38836b06d41a88030836b06cc52c822100d205dc64c92bb111e13ac01840f9836605dc07c8c98836705dc0118c9882ef05dc26b8cce82ef0b340bb41a9a692025a0c0c67b0cf2262420b40b18b9e02c4699415b997a2bb463c85930ae2224c96187bf043e001c2f640e98bfe183c335855081bb160407440978046025a045c49d08fd013e4c6897c8047008c166804f08ca117c314846d0896362c1828b98809f008c0c08583059a1a0c9298613132a056c02780bf0f0e4ef440389a50d7a06ca031d02b092647aa011c2cd132a0604341804f0c26008c62b84630d020374232866b05864ef493d86bd100e006c138930509ea081a011c2cd132a1a0c0c0804f0c2606a43e48657251e259401185ff0cd603745c381b5039206f4031808a837b0b3434187c911f606f2031c181009e0b3432f806900c6307a0e4c2cd0d06184c4ca80230bfe03740c081a912ca013c3e4928f0cd62e1c012808b08124ef46fe8b8c836b0b343418613132a008c2ff80dd030206a44b2804f0f924a3c3358b870e76266c18886bd0cbe022e166808a804706041668683132a06a44b2865724a6129c316862b08be1f240da8023037b0b0c17941b5830229d40e241a983020b3434182c90c26013c2bd81a901162a1c0de81b505be01a45978408837b060402783c1037906d65ef812b040606d472a41bd844e08c440a88c3037a117a0c0c1810229069e8f5910d0ff2477a0c0c1810f0e00bc3c280bf0b060b34929827b0c26216415481a704de4ef440389a50367185c59f812a834f06043c382cd0f0a09ec3148681034e1cd43bf845f06b604d20d3c46504de118c0c08787059a112c3c2827b0ef20dd49af86290d02160c05f835b277a2c042a492d512c632920c0c629059a05e6184802f1b5638d41ea86f482eb2a3402f411d88f609c2079ccb906a231d2060c085133502561a684d710c901d65e5807517ae17340cc817505921a4a03ac887012a2f940798887179604740158be701822f5c443811d00562f9c04a8be506922a8c1a58b9502622e8c1cd807517ba155498e4131876a1f8c1718d9b04c6492c3b082ea823b2f2c08e81a6812b025444340c18b962f5a04ac09517ce03045ca8131175e1f344de4131812a2f9c0158bcb154601d45ee8593034e223c2da88cb17c20724a0640c180ea2f74551856102622ebc48381790b26223c408886b12260302098c09517ce00ac3df8aa3043e2f2c03a8bdd029a273c1df8be10b6a18540f88131041502565518bcb0c22239c44a8593175e077c04a4175975e01d45ee8aa30ab64c740fd81a680eb2a8c349807505922eba08ec5bf17ad01d60ba8be50be203d42c9888f102221ac489840b086a03045ca80750556060409540c186a2052c08e882701824fec5a284f082eb102c2ba817521be04aa0bacbd70aea1c1403a85d90e720d243778be70b82069c079d173175d01d644380f317ce01d45d78175172a0d2c2e481a682eb05d45f280f317ce221c03a8baf114a223447c888b10f6224c40f8bd71182085a0bac0f317ce221c03a8baf121e2f5a03ac07517ad02561648a2280eb221c0798be70b92084c2428567026e237c46e8811259a15a45d18887026e03cc5f3821303620ec45ca814b048602540ba834917ca168c3e88a2300ea17645de40f3910e03cc0d9821903d62eba10ccbd70ace086c967834906962e8c6898b9483672f94443857117ae170c09b836511be23744738811259a22542c98baf04322e541ac81b11dba2e8c511817d03662f2a10cc34f048503ce3888b950e0a221c5f2834f029603cc6b08bd6842f221c5f385cf175e1eec5a6821717460f0c3a4856911561dcc098c1310431069e0d38bd70ace2a8a105d3a128121b820fec0110f1907ee5d789e5169a07ec67c872883f707f4551835106962f944168b9483bf03d434941db88be075e315815f097212d40eb81db1b41075e76880970cae05820ead3bd08bd072626f8844837b109466e40838c0e020a0c1c0a10dde11ba0abc30f022a055c1bd858682af0b341bd81fb027e055c02481d5005e075c0de81c90d624aac15f929f04ad055e16682f503f60d24165830f06ce0d6c54693bd06f607341e48157277a0b340ea82cb044600bc0eb81bd02621acc35892ab058a12fc0ef858d09f2060c0018c6e83f707ec1b3857a83f707ec9de899f1bcd07ee6f381bd06420dea0fac2ef011d07c62ac93f926521b820efc3eb0b5100f601e8fe720b23a6c8254037a05e00dc81441dd911240f20d5c7590f9629144f5878d0022290433c835b14560b142ae82d3065d059e01d82ce8053006401441218c1a0482012c2cd02cd008e0118024833f32943c9418d946a26aa0b7c19908e9056e166854482b30db429d41358c1e1492094c0350a1d039e171836881c7038c48240b9899e0ac205bc0b714a502be26e82cd018e18a46b9868502e23a5a040c533032d001e05c82cd015e095c2d88135031a020407392e3000e3a544e489bf0b9626e2003c227000e0b3430d8dab0861039e2d880af017204d4040818d059a1e9438d93711c6a089c12b80e709ee16c423485ad04ae01549e04081831a095c27b822701ce0b344228129010234ac971827b00aa1e62040c53f16fe020209ac0b9059a04d42e384cd10dd) (q (ReplayFast.packedGroup 6 0x2b2c00d81f480df2acc9738041007a016c1ad806b0026025c13782cd002a278c104403d802600f2035c02100821ac405f82c50d660b341ad806b27be055ca608a79051101ae009809700820b2c01082cd02a204240e688b50d6602fc83a82c504de01ac9c8875118f6134c50c406b8082004c01080970212073416686b30d6202fc83a8679058a157453c828305d20bd420883cf041100860208013012e09b435886b3059609bc16680c70d52008433c867b019a00fc02d819306ce047c59d875905060fec1228cb50139016e00981cd007b025c6f340218082004c16682cb007a008402082c500b61394426405b80820b2c009809700de0084166820104de004c01f809704da010416686a9023e01ac02d8ca70da500f601e8e9080b7016c19583af193d01ce1ad9458804309bc0098021011a00fc02082c5014e177c04b826d05961aa400a80731d2204b2046c255008101ce13b8ad503a500860208013012e0b2c166802100de00f61b3835b011a08ba010c26f0026025c2ef8e91090e069a009c0210c56004c73f40218342004c00a8041059a01cc066826f26ea03f49218021086a09b435886b305961aa41b3835b07a6023c33a80d90bba00f408f85f303a500f60a988870fb603fc992401580821ac435983670a21004e0109375086a01041668073019a18ac13686b10d660b2c13780c70d5219e4255934900d237f400c801b00660a5423c809f007a016c195812708b2037c3d180130f0a0bdc59f838d093e313408f8fe31f8614140c4401384da010416680c70c564dd4093845901be1bdc35883150a9a19e49a48019052a01cc066802104de027c01e832b00b6085435984ab003611e40198dfd00d210d416586a906920f4c04781ad189a004c06c92eb002a02cc04d8129123206aa00ac2331fd63f8c7ea8fe11f86187400a4127813e00f402086792692006414a862b059a031c13686b326ea1ac4255802100e603341378a8d18f5027e020867900424dd4315826d0d621acc16680c70cc205941f48459031900f6020826f05961acc358862b00e64dd40108679059a031c13684ab1bfa4d2400d8019052a221c23c8069019a0d24652857b0b8e118c2a48ae7092e1dec5c78a0f02de13fa010c09f0efa010435980210f161ac43158679059a031c136937509564d2400d84790b4e0604039803d060e0c2416583490c2e15ec1298ae6813f01cc02082cb06ce00f41ca8349033d00f602082cd00e64dd431582c504da1ac435980c7007a19b44268293070a04e45c181c9013d00f60398133024e177402080730266049c1438307061200f416680cd04de01a40c18b7d1e5504ce1838073061200f402082cd019a09bc9219375086a09b435986a900421e2c03481831e5a3c746268f1a807b4d2402082cd00e60334137924326ea10d4315826d0d621acc06386a9003601a40ec81330ece19e4255878b08f2060c2f9813d092200f209ecff3208a31347f04133808218ac5f7819703b201a400d82cd00e6033413781271ae6522c1b3835b05e213d42ee8b7d0e26060c49c85210be6403c82b90591b2a3f9a096c0a3025a085402d832b189a06e2096cbb9110d047e7ed819b2059023626c8789011901ce03993748213010416681510b0101ce315826d00821ac4359826f059a031c354843500e619e405f84ab06f606a4034801900360a5423c884525d6042422c80df131215ea084d361018e2fac9218a29023e04cc08482d7025a0222099cc33025a1c7479641098c4a1d9c0cc88910212431446892308213313408484931fe9047e5bb8a33037604b42b88211085a3fe4310837e8213455486a819520e501ce03980411ae618ac16680c702061acc358835f29160a1c08484630d760dbc1ad8712821301cc0208d730c560b3406381030d661ac41af8287035236ec00d853d08f101ce02082cd06f6010407e82870c560b1435886b3059a031c35481e508324b9c6b9948b00d22c1c342810306120d6c17e807308b204241b3849482130b3429e825314c901ce326841904da09bc231807305e61c4c299812b14ca16fc0da409da0a63f946268ff48113435c7ac9131088a44ca020c68302f2077c1b18367012e01040b083c10112153422c81db021102261b381df02f201040b083c105e20c1c04b93bd06c609bc0af8349027a07c440d830d026629f4194811f0f7e04dc04e800f216a000c7e590830db20fb4044814683e310740ed413d82f20d9c0ef8a8d008205841db83c106c609b47dd8109903604cc33b933b065101060bc81df06c60d9c04b815f0c5611ac2368309061e02fc37580cd03e20424546857b027a0b4425c804083e3031c1c3830d0082206c1948137014507ae34180bf0199077e2c38179822a05e405f93b482f3160c08a82f7004605e42368309071a0d9c9c4826f059203447488023276a216478b87851cb222d47ae4179822a09bc011858302f21e1c3c283671e2e0c3c3554179822a18a40bc41cb8c7a01e20e4c3e5045906f63158684836b165c2d285f3053a03fc8c48a7722f9060e249849f23020a7489241778f622d5c1d384b682a3161c06382570d3205dc0c0845b0cf619e40c1925102a2109c2bc417784ae1a6406381658cf619e41ed40f9836634dc1658c7d0366050c0348177193203e498f8cca81f303e403481771932) (ReplayFast.packedGroup 6 0x35cc22c806500e2071498893430a722b8c53582cd02860184095865f0812131413482cb032e140458d8009008e0d44689829700620f2c4a64063809600dc009927500c5019e20480f8809700dc009804b00c701943b58270809700dc0258e010a6e192434c82cd018e004c11c858080971acc025405392ae140409d865480971a6402587a3059a031c20f8013006e08e4708404b802600dc22c8065058a1a6413493b105e6384401b403d806e004c185803d0d320194575806a807b00dc185801300ca00dc33d8a6b09ce065a01bc2cd018e004c01e8053006e1a54009802b02e900de01b806700a600f402582cd18ae1194342828701064b9c49d8dfd1599014e01e801300a600dc0368d73059a0334358804b018e1acc62b8465059639fc081828700d24b9c0ff81a326fe09dc2ed80d300c501b601b82cd0d62031c33d80672762107c36787550f96004c0a2810680cf00f40098053a686044201ec037059a031c211803d0d62106a01ec145006e522c009866f2622012c6718322806f004c01b8e0100ca004c01b8e01023900de01b801306a500de00982c50d661ac402582cb059a031c324826900ce49d46c88b0f01ae18ac3148711032e00dc07583e725cd00de0e683350e220b3406380532552344c470803d032600da025c06d00de11ec162806d0026012c138406f858a01b40098065009738040258b0e80db11940098111059a031c0b6404b8026012c17d92af00d70b146c8404b859614f40098d0f058a019c0cb80bb0c5618a41c083df039a037455085810095019e32480130d621acc16281f8809b057c341862b002628c46c586bd250207dc76c8b2480773c847b3829d1ea100b60098270804f0c6c4bd8318803743d401d806921d6187c013801321ce111c0338683005a3f5c3bb889d113623bc3ee806b014a006c3c2878721e606bc874401b8ece013438f801a80d7004c01590e6805b009c0118683002600b48734067804e004c0338587010a001c8794067804e1a0a01dc02700763f5c24e849321d6057c877403b8026439c01d8023005a1a0a01dc013271243ac341849b091e43cc877808508f9009e01d802721e500ee01d90eb0c5601a4033931b1fad00ee16680130076123c24e90ef1fae22a408783188077111c30f82cd018e1aa400990e71e9e103444d87dd0caa4a6c38f90f1046a0132013c6a90026439c01d90eb088e126c0138f4f009a01dc206403b80d2019c2488fd7135a43ba013c629059a031c354801321ce0fe430f844709361ac435982b51e9e019401d840d11e6226444d86350c7649f43ee8103047a042c876929b032e436487790f1004e29aa033c0670c56004c24f90f326c22a22033c287092643ba02dc51f02f500d6003931c8067159c42f401d8d42001200dc6530bea1b7a00cc02302c1005e04293b4801f49d4138400580264ef41858dfd000a003c9ba93490d7a10d4019801b003201a400b849302023eaa007c0051bfa01a418593bd00261af49ba9243086a003c24f80199e5e3c6c7908f2d03163c9a007d3bd0c5649ec002801b0bd1001635e80051bfa01a418593bd001e007400c849f226a00d489b4019a77a0c2c6fe800500d2003c00c801da4863fa47ef8fc31fd622ec0654019a77a01a4002800f1bfa124c00b91270036016a00bc01315120a1a007c0131fb2127c249910321fe004414340058036003c6fe93bd0c5649ec00c824100d2004c1388e29003a0014315927b002e09040098067037a1a0c6b98667058a1acc13388ff063d019e120801315110076009862b03b20c8a007c01b1bfa01a418593bd00264dd421a8023001e1aa40eb802325a5003e3108039003a003c02c91bd154a405c69c81990125003e01c824910621f7432a81dd0e3e03fc03e800e803b52644a888f10982061200dc62b24f6006c00e806700d6522c6b9930702060202035c0670c5649ec00e801b0f9619e4358857308f21d5c1fd4067a6ea008c315927b003a006c34192530c263b44983819d0aea1e0c0c84005800a415c8eb90c9231248d491f816b053a2422002c067093241347e7800520b5019e91690b7000a489202dd129224204148314035a77a3f9c01a830b223e187438f80ff088501061618d90807b27f41c1402d80560332010c57900bd005600a8a7309a603e200ac023195a133407c40138082004c01e81cd0042016c08783070f1616c404b82cb069200540338d750a86175439885990059016e1b3805b0026025c2c0405b80b6019e0208013039a008404b86b1059a031c45a81a50302005495b405b8042004c13680410d52016c9098fb72476456c0b38cf1091e0154913405b8026025c00340218082004c04b826d059609bc354802100d60d9c02d803d00de055c187803f116a0274033815b0fbe3d74044876f0f29019e0208021007a004c04b836700de22d417a815700b601ac165826f069201b4039806718f62ea43b2864080e7016c02082cb00d6004c04b836700de22d41a4806d05ea0b3411182c50822073c196874507ba0a02037c0410d6600f402d835b06ce004c04b82c50d620b2c137834900de16c42de88b51aea278c208825680df010401082c503ca25a49ef806f00d6010435880210d660b140f293df06ce390404685a900e61444047408d84de010435886b307a60d6c03582cd254e)))) (q (q (ReplayFast.packedGroup 6 0x7c7a9848f191219ac7c5401f8066007c2c18036806700cc00fcf871d223d140098f77093a126c2478f231f223e2c00f8017115100ce7b4800d002600dc01e80f500e63c8c646849f276a02d47c8401f801a09040518349003e3e3c191827917fa3e1a00fc043001a092441a88ef105e1884019801f1f2a1c7c11b8f8d0a6213cc7b9826b0122147c7b087691f0d007e004801e8067003401789d51f12062c11a8f94803b09a47b04003803a000c009801515d2159c02f8daf00662b8465d4033803a2ba4019804116b600543dc89231ac20e840a586be808345cc0014033803a004c00a8ae90ace017c00180330b82057465d401d802a2ba42b3804116b6013400e8c74809b000c00987d1009a32ec3778b0c809b000c3e88ae9002a01045ad81370b86087c009848511ba4b342b48c5307620b745288bbd075202c2020c00322e600540158cbb0b822ba42b38003002631d45f1931d073604c4629401da67601d2001ccb9009a31d43e0804116b6004c00a8ae9003a2ca409b84ed00060164659814b1856344c9578c5302460bec181839901ee01448d1851923590136026804116b632e400a8ae9026e0d3c61581b118a605f4410839d00e9010665c8013002a2ba4594804119761b6c026801d069e30ac0d88bbd119a314a026c01315d22ca403f4041805601fa016c02d009a01041ad804d008207b440380e3059a0b2402e82c3004602ec93a8e0105c6043407280d10b0231ec66d8a7100bd0176026805d00810136011808d04da07b440380e3059a03d4017804d0b46024c0e08b570f621bb42ca409393e64b8a026c1ed100e038c07a804d25ca03ec115806f0125013616681c1009a2d5a046c26d011a07b440380e3059a00bc1738d51004607045ab8095009b01341d483a3096e0b843d8404d81ea325c4ea804c812b0b345ab85a3029e2dec41687b105a605dc25b89d50a5a10fa049cc97087a260a046c26d012602340f6880701c60b3407a85830c52148c164809500f6259439f865707221534971837103822d5c99d856c812b012c64b893301a1024e0f6880701c618bc049862f022902360f6880701c6117c31781150119024e43183228117434404590fa811b117c202926b1d550226044862d1386076415440898046095a041c53708a1020640381ed01c501f616685830c5a4bfc4a3407b818219ca024c0391c3a17d40db40018092000449a80ce80ef4b144e9406f859a0252036c02308f50176166807a809b0b2402540458c664b82006c04500d600240268e9123c20034887805d25561fe48f6405d80d6028c49f805c808b01ac004804d1d224784006910f02d240b2006c06b006e18b400491e1001a123c340866b23d900361348e911f2600248f0826f00d601148168125001a01760f59200808b452402e91ab01fe022c6c985ef0c461fac900926900da0962006c0a30c460fe47c98e91008a46ac037816b001a257a022c26f2546228441c8623008a4ab4887406f82d62182035c06b00e601bc03582cd205a2f6c24f92f523fa004c042407380464e22037c06900d73e4c8f084490026008c8d5806b093a00c42be8c6b02e600d2035c013059a1a0c042806b23f901b61938301232501ae2d8902d00121a0c00380658012004c01180cd03d60284339816080c7158c2ab81a480c30024341404b80c20d341a488e514e20074346806300da340c015806b00ca012c1928acf168e084c621827502fa01bc169837710fe22044658857055a2c4c128868f18be14bc638406f84ea4abc0bf8c71029a01bc636807301aa28ec06d92e31c0210c4322834080e70f340b1406f879a03846798857104501ae0368d0300d601841a682e30bf60edc0e7406d803a0184538806311ca01ac1a6820d00962b3c6218d9b0d5a2d1a035c061069a0d243d187450f4a23940358d1305c61d6407383430682340c102825100da018a00ec01d1c1101b63db804b18e21bec42d84bb18d901ae47283cd14e21d1400e834d069201ac032806d01e60d4434687bd188609d41068d030eae31cc9bc888110fa215c47687b50df6094462f8c7080db31dc65c8c0503d23152035cacf15d207a45614065967600ac55c4063809631da030c34d0692096c00e82c300c202a41da87e280c30d34161822d0692328c12d806105c61f8c056812106820f443d5801d0096083c1404061803a012c7dd82808097012c1a88061003a02da030c2cd27c632e2025c117003a12b2023c62900121e1c1638dab03c100f60118037809a0026023803d006e18a43588009015e4b02023c03d006e1acc358862900120b3406380130cf21a543bc83fb0af64b0201ec01d0012117a01bc01d0012118c002845e803b004c00e82cd018e00dc45e8009116a382c00486b104ae12ec10280fb059a063c009801d018e00dc45e805f007a0b2c4f08a71000e1a243f3833700aa0334262869c807b004c00e805f059a031c01b88bd016a0b2c5388c3709a628ec52a83a5006900de00482cd018e03a412b401d803a002416680c70026095c0c7869927a212ec0778037291635cc9628065071e160201bc00904ae1a64166818f0232031c074867b0f961d5c15b811a8013012c031803d006e004c22c806502560b3400485df0c162c6c2d88a6b0a9a1ac435981e7049e4c72004c03d00c6522c00980370096) (ReplayFast.packedGroup 5 0x159c54784850de6307446f802103aa232c2fb8c7e8017001c0018001059200c4378802513160b345ef8a8f01f100060018007004a0b24017803100020fd406280c3030e179449a82df0f461eac27b92e31b36268c270842100e209fc0274001844e050409f87e501860002003c023000e01841648003059a2dec025800b01a236c43f182e31a261c3c1308269004e04ba005c003059201840038b7b0096007422a806a800f01841648003004601bc377807a800701a41648c01000e000c00d800b001a160c011801721f63de48b187c3007201548d8800f094622dc7694017800e000c00d800b002e00342c1802301ea11347a28f5121b6441c88180550452188c87f8899177e49f421590d0800f001c00691a321f230047a24003800e003407a8003234643e400e8c011c664692001cc01059a008c0018007001602ac161801f00aa31040e087b110d21a2c10e8c83120622344258f4505463de48d781c72361006e003801b0f0e4ed200dcc011506003413882c30036007c1d580f52346263c00e401f801a03d487d8f51220a335487e401b8c52008c93a80bb0c921b2403b4007801a005c011801b000e440a00dcc010b06008c7a2916305362ed2005c00d00160e54016400b8586003401f880703da160c01182cd01ea3004001801b0332078c27b8c1300761ec4434868b043a240c00f840d0c3e148413888a112c20b5493a87ff001602f480b401b9c0e0b0c006858300460b3407a8003003618dc5d485eb17121a3448180c90521006e2c1800d006a304c7a2800d1fb2160c609801b00760b0c40381ed059a03d41db89b11b56011c883862312c2022c02b826716ca2fda00dc00d007e160c07a83c30ece1e1c0428f45220e440c7ec90db0a32021c2c583f110121ae417d801a806b324443a400d80460b3407a8089059209a46008035100e020403e80d1228600348d1801d0c3e2efa01ac62d004607444e182a904ad00ce16680350de500862ba93ae803f018c010401d803e3d4c13780431d223e1c006803d003a007c7a9826900663d8449583af062e092a021c01f0d7a3d4a020c009000500f600f8f530d7a00747b9800d00263ddc00f8f5304d23d84193863d007a028c31681130d523e1c748861f049600cc28a807912560ffc7c78715113249a442e863f0d823e247c694610e7a14c43c2827b27b2056201ec01d003e3d4c006801304d20c5c4958435008a3a4200ec01f1ea60bfc00f8f5300263ddc00e83011f2a01b400680a31f0e3a44125805a803b00dc7c3824b1d22003401e80371f0e007c7a980330396007201ec00d003e3d4c0098f770e3e0c047ca40338012)) (q (ReplayFast.packedGroup 4 0x1d9c00e8435001a00bc00280190e2a004c153801b00520b9401f84d100a500a6052803101f21bc4280895709fa170c02483ba8037306403340118f461e6c009802b002230640fe80f9037e026200cc009003a0064017800500c2003c00b801b004a0b04013c009128218b4309802f003e03b4078808308bd006e00e8009005e0014030800f002e1e8c3cd8613002609c400d8061003a002400c8025877a002a00dc25b0291005e00480130ade112c20b8018801f007400487ab0896494c009866700c2005c00c8c8904e20ef4012400d803a0184006800f0cd6015496485d300c9003e00e800900c2004c00689cb0016003c15c8529004e00bc9de801b24a6075425c81c5005a0062007c0610012004c00689cb001609c400d800f001218b413489811b1600a200ec0090039009e0048026805f002400e800108c90056004801509a203e2016c1c304be267c2194001800200da013c00103d5009600082ba804700045924003800605c2010c00103dd007e0008a9e803b00042c3401b80020de200bc00315b1003e00094c0801b0004066400b80020b42003c0010459000e06380018026000c26880008007000401184cd0081000601182c9006200041ca80330ace2032000c1b3000e002c9e0800300020b2454a806900621bc4012898b059a) (q (ReplayFast.packedGroup 3 0x7403080050f0e003c00480170026000c0fb93090016009c0114003803a018400280090c521a04017800f24a6000c42c80170f36004c22f9281026a14dc0418ce91b460c0453a400580c2007400780170f461e6c0048613005e004c00c8575054e00140058021000e1e3498485d703e6003421b866b07660552006c4f3261e023a003c00900490016017801d003215d4002800924a6184c16080070c5a250400f92db08bd001e160806100260064153801d001e005c3d1879b0012184c011827106d60974003878d171e35aa003c02f001e018400e80170f36006400680050aea004c1538011000e02e43c5801500c2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34779 : (runProg 6 (evenMask 217) (s34779,get4 s34779 0) p34779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,Z6938,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4758,(R Z7731 u116 116),(R u79 Z749 79)⟩,⟨Z1736,(R Z5464 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z6246,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3594,Z7096,(R Z167 u20 20)⟩,⟨Z1039,(R Z4910 u76 76),Z1039,Z1039⟩,⟨Z1912,(R Z5720 u102 102),Z1912,Z1912⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6472,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u40 Z368 40),Z3830,Z7233,(R u40 Z368 40)⟩,⟨(R u90 Z1323 90),(R Z5031 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2141,Z5914,Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6674,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4278 u86 86) u102 102),Z7464,(R u15 Z630 15)⟩,⟨Z1480,Z5192,Z1480,Z1480⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6088,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3217 118),(R Z6825 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3458,(R Z6979 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z4794 u86 86),(R Z7788 u116 116),(R u15 Z766 15)⟩,⟨Z1798,(R Z5601 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2545 49),(R Z6282 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7123,(R u65 Z233 65)⟩,⟨Z1093,(R (R Z4946 u76 76) u86 86),Z1093,Z1093⟩,⟨Z1942,(R Z5760 u102 102),Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z6514,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,Z7266,(R u65 Z437 65)⟩,⟨(R u90 Z1339 90),(R Z5077 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2189,(R Z5972 u68 68),Z2189,Z2189⟩,⟨Z3087,(R Z6719 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z682,Z4470,(R Z7631 u116 116),Z682⟩,⟨Z1510,(R (R Z5356 u86 86) u106 106),Z1510,Z1510⟩,⟨Z2338,Z6124,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z6847 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7011,(R u1 Z42 1)⟩,⟨Z864,(R Z4852 u106 106),Z864,Z864⟩,⟨Z1826,Z5650,Z1826,Z1826⟩,⟨(R u113 Z2632 113),Z6334,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z272,Z3701,Z7162,Z272⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4991 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2034 40),(R Z5790 u102 102),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u49 Z2932 49),Z6556,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z502 90),Z4002,Z7331,(R u90 Z502 90)⟩,⟨Z1389,Z5135,Z1389,Z1389⟩,⟨Z2235,(R Z6013 u68 68),Z2235,Z2235⟩,⟨(R Z3122 u116 116),(R Z6740 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z704,(R Z4564 u106 106),Z7656,Z704⟩,⟨(R u90 Z1545 90),(R Z5381 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u48 Z2360 48),(R Z6160 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3271 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,Z7043,(R u1 Z100 1)⟩,⟨(R u84 Z951 84),(R Z4874 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5691 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2718 49),Z6434,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,Z7197,(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z5013 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2084,(R Z5817 u106 106),Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z6600,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),Z7423,(R u79 Z557 79)⟩,⟨(R u84 Z1429 84),(R (R Z5158 u102 102) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2252,Z6052,Z2252,Z2252⟩,⟨(R u127 Z3165 127),(R Z6768 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,(R Z4670 u106 106),(R Z7694 u116 116),Z720⟩,⟨(R Z1631 u24 24),(R Z5409 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6200,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z6945,(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z4763,Z7744,(R u79 Z753 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5479 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2531 113),Z6254,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,Z7108,(R u1 Z201 1)⟩,⟨Z1046,(R (R Z4914 u76 76) u106 106),Z1046,Z1046⟩,⟨(R Z1920 u102 102),Z5729,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6480,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z393 88),Z3847,Z7238,(R u88 Z393 88)⟩,⟨(R u90 Z1327 90),(R (R Z5036 u76 76) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2145,(R Z5942 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6686,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u86 86),(R Z7483 u116 116),(R u79 Z646 79)⟩,⟨Z1492,(R Z5317 u86 86),Z1492,Z1492⟩,⟨Z2302,Z6098,Z2302,Z2302⟩,⟨Z3222,(R Z6830 u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,Z6987,(R u65 Z28 65)⟩,⟨(R u79 Z787 79),Z4811,Z7811,(R u79 Z787 79)⟩,⟨Z1809,Z5611,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6298,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z244,Z3649,Z7131,Z244⟩,⟨Z1142,(R Z4953 u76 76),Z1142,Z1142⟩,⟨(R u40 Z1984 40),Z5767,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2859,(R Z6522 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7271,(R u65 Z447 65)⟩,⟨Z1344,(R Z5083 u86 86),Z1344,Z1344⟩,⟨(R Z2210 u47 47),(R Z5986 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3096,(R Z6726 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z688,Z4502,Z7638,Z688⟩,⟨Z1520,(R Z5363 u86 86),Z1520,Z1520⟩,⟨Z2343,Z6132,Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z6855 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7022,(R u65 Z66 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4859 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1831 40),Z5660,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2636 113),Z6346,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3716,(R Z7167 u116 116),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4997 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5795 u102 102),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4014 u102 102),(R Z7350 u116 116),(R u15 Z517 15)⟩,⟨Z1394,(R Z5139 u102 102),Z1394,Z1394⟩,⟨Z2240,(R (R Z6020 u68 68) u116 116),Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,Z4586,Z7663,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5385 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2364 48),Z6172,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3291 127),Z6895,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7049,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4878,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1873,Z5707,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6445,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3765,Z7216,(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),(R Z5018 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2107,(R Z5822 u106 106),Z2107,Z2107⟩,⟨(R u90 Z2995 90),Z6616,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z576,Z4142,(R Z7431 u116 116),Z576⟩,⟨(R u84 Z1438 84),(R Z5163 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2257,Z6060,Z2257,Z2257⟩,⟨Z3183,(R Z6782 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z726 15),(R Z4738 u76 76),Z7707,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6212,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3327,(R Z6914 u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z6970,(R u1 Z12 1)⟩,⟨Z758,(R Z4784 u86 86),Z7758,Z758⟩,⟨Z1782,Z5587,Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z6262,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3617,Z7113,(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),(R Z4920 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1926 40),(R Z5737 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2824 63),Z6492,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,Z7247,(R u1 Z411 1)⟩,⟨(R u90 Z1331 90),(R (R Z5041 u76 76) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2149,(R Z5958 u68 68),Z2149,Z2149⟩,⟨(R u127 Z3063 127),Z6698,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4310 u86 86),Z7577,(R u79 Z657 79)⟩,⟨Z1497,(R (R Z5343 u86 86) u102 102),Z1497,Z1497⟩,⟨Z2313,Z6106,Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R Z6835 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z6992,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4836,(R Z7834 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R (R Z5618 u102 102) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2576 113),Z6310,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z261,Z3665,Z7136,Z261⟩,⟨(R Z1154 u24 24),(R (R Z4957 u76 76) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,(R Z5773 u106 106),Z2016,Z2016⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6536,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z459,Z3886,(R Z7284 u116 116),Z459⟩,⟨Z1366,Z5089,Z1366,Z1366⟩,⟨Z2217,(R Z5994 u68 68),Z2217,Z2217⟩,⟨Z3109,(R Z6731 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z692,(R Z4526 u106 106),Z7644,Z692⟩,⟨(R u90 Z1527 90),(R Z5371 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2348,Z6140,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z6869 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7027,(R u65 Z70 65)⟩,⟨Z917,Z4865,Z917,Z917⟩,⟨(R u40 Z1835 40),Z5664,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2670 u20 20),Z6412,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3735,Z7176,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5003 u76 76) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5800 u102 102) u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4046,Z7361,(R u15 Z525 15)⟩,⟨Z1413,Z5146,Z1413,Z1413⟩,⟨Z2244,Z6032,Z2244,Z2244⟩,⟨(R u63 Z3140 63),(R Z6752 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,(R Z4618 u102 102),Z7678,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5390 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2368,Z6184,Z2368,Z2368⟩,⟨(R u127 Z3297 127),Z6900,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,Z7058,(R u65 Z130 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4884 u106 106),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1886,Z5711,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6452,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,Z7222,(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2131 u106 106),(R Z5841 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3006 90),Z6654,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z582,Z4186,Z7438,Z582⟩,⟨Z1456,Z5167,Z1456,Z1456⟩,⟨(R u48 Z2261 48),Z6068,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3199 u54 54),(R Z6792 u68 68),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4743 u76 76),Z7718,(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6220,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z6921,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z6974,(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4789 u86 86),(R Z7763 u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1788,Z5597,Z1788,Z1788⟩,⟨(R u113 Z2540 113),Z6274,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,Z7118,(R u65 Z225 65)⟩,⟨Z1075,(R (R Z4941 u76 76) u86 86),Z1075,Z1075⟩,⟨Z1933,(R (R Z5754 u102 102) u106 106),Z1933,Z1933⟩,⟨(R u127 Z2840 127),Z6500,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3864,Z7253,(R u1 Z423 1)⟩,⟨(R u90 Z1335 90),(R Z5050 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2153,(R Z5964 u68 68),Z2153,Z2153⟩,⟨Z3080,(R Z6713 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z671,Z4426,Z7604,Z671⟩,⟨Z1503,(R Z5351 u86 86),Z1503,Z1503⟩,⟨Z2326,Z6118,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z6842 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z6998 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4848,(R Z7841 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,Z5629,Z1821,Z1821⟩,⟨(R u49 Z2596 49),Z6320,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z267,Z3686,Z7151,Z267⟩,⟨(R u88 Z1161 88),(R (R Z4982 u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),Z5786,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u26 26),(R Z3975 u76 76),(R Z7291 u116 116),(R Z480 u26 26)⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨Z2224,(R Z6006 u68 68),Z2224,Z2224⟩,⟨(R Z3118 u116 116),(R Z6736 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z696,(R Z4554 u102 102),(R Z7649 u116 116),Z696⟩,⟨Z1536,(R (R Z5375 u86 86) u106 106),Z1536,Z1536⟩,⟨(R u48 Z2352 48),Z6152,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6875 u68 68) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7033,(R u1 Z89 1)⟩,⟨(R Z941 u20 20),(R (R Z4869 u102 102) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1846,(R Z5672 u102 102),Z1846,Z1846⟩,⟨Z2700,Z6420,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z314 15),Z3756,Z7189,(R u15 Z314 15)⟩,⟨Z1254,(R Z5009 u76 76),Z1254,Z1254⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5809 u102 102),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2968,Z6588,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z550 79),(R Z4084 u76 76),Z7387,(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),(R Z5150 u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u48 Z2248 48),Z6040,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3154 127),(R Z6759 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,(R Z4653 u106 106),Z7684,Z716⟩,⟨(R Z1627 u24 24),(R (R Z5401 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6192,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z163,Z3586,Z7070,Z163⟩,⟨Z1027,Z4896,Z1027,Z1027⟩,⟨Z1894,Z5716,Z1894,Z1894⟩,⟨(R u118 Z2781 118),Z6460,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u40 Z357 40),Z3809,Z7227,(R u40 Z357 40)⟩,⟨(R u90 Z1319 90),(R (R Z5027 u76 76) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2137,(R Z5846 u106 106),Z2137,Z2137⟩,⟨(R u63 Z3023 63),(R Z6662 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z590,(R Z4266 u86 86),Z7443,Z590⟩,⟨Z1470,(R Z5176 u106 106),Z1470,Z1470⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6080,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3208 118),(R Z6819 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4749 u76 76),(R Z7724 u116 116),(R u79 Z745 79)⟩,⟨Z1712,(R Z5455 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2520 49),Z6232,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3370,Z6931,Z3370,Z3370⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,Z6941,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4759 u102 102),Z7736,(R u79 Z750 79)⟩,⟨Z1737,Z5465,Z1737,Z1737⟩,⟨(R u113 Z2528 113),Z6248,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z194,Z3595,Z7102,Z194⟩,⟨Z1043,(R Z4911 u76 76),Z1043,Z1043⟩,⟨Z1913,(R Z5722 u102 102),Z1913,Z1913⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6474,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u40 Z371 40),Z3832,Z7234,(R u40 Z371 40)⟩,⟨(R u90 Z1324 90),(R Z5033 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2142,Z5918,Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6676,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4279 u86 86) u102 102),Z7475,(R u15 Z634 15)⟩,⟨Z1481,(R Z5314 u86 86),Z1481,Z1481⟩,⟨Z2295,(R Z6090 u116 116),Z2295,Z2295⟩,⟨(R u118 Z3218 118),(R (R Z6826 u68 68) u116 116),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3460,Z6981,(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4796 u86 86),(R Z7791 u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1799,Z5605,Z1799,Z1799⟩,⟨(R u49 Z2549 49),(R Z6284 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,Z7124,(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4949 u76 76) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1977,(R Z5761 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6516,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7267,(R u65 Z440 65)⟩,⟨(R u90 Z1340 90),(R Z5078 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2191,(R Z5978 u68 68),Z2191,Z2191⟩,⟨Z3089,(R Z6720 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z683,Z4474,Z7633,Z683⟩,⟨Z1514,(R Z5360 u86 86),Z1514,Z1514⟩,⟨Z2339,Z6126,Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z6851 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7012,(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4856,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1828,Z5653,Z1828,Z1828⟩,⟨(R u113 Z2633 113),Z6336,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3703,Z7163,Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4992 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5791 u102 102),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2940 113),(R Z6558 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4006,Z7332,(R (R Z507 u76 76) u106 106)⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨Z2236,(R Z6014 u68 68),Z2236,Z2236⟩,⟨(R Z3123 u116 116),(R Z6742 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z705,Z4568,(R Z7657 u116 116),Z705⟩,⟨(R Z1550 u86 86),(R (R Z5382 u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 Z2361 48),Z6166,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6884,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,Z7045,(R u1 Z101 1)⟩,⟨(R u84 Z952 84),(R Z4875 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5692 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z6436,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,Z7198,(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R (R Z5014 u76 76) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2095,(R Z5818 u106 106),Z2095,Z2095⟩,⟨(R Z2990 u26 26),Z6608,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4116 u76 76),Z7424,(R Z562 u76 76)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5159 u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u48 Z2253 48),Z6054,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3166 127),(R Z6774 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,Z4706,Z7696,Z721⟩,⟨(R u88 Z1643 88),(R Z5410 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6202,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6911,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z6959,(R u1 Z8 1)⟩,⟨(R u79 Z754 79),Z4765,Z7754,(R u79 Z754 79)⟩,⟨(R Z1762 u106 106),(R Z5491 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2532 113),Z6256,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,Z7109,(R u1 Z206 1)⟩,⟨Z1048,(R Z4916 u76 76),Z1048,Z1048⟩,⟨(R Z1922 u102 102),Z5730,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6482 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3848,Z7243,(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1328 90),(R (R Z5037 u76 76) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2146,(R Z5954 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6688,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4306 u86 86),Z7485,(R u79 Z647 79)⟩,⟨Z1494,(R Z5340 u86 86),Z1494,Z1494⟩,⟨Z2303,Z6100,Z2303,Z2303⟩,⟨(R u118 Z3223 118),(R Z6831 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z6988,(R u65 Z29 65)⟩,⟨(R u79 Z792 79),Z4827,(R Z7812 u116 116),(R u79 Z792 79)⟩,⟨Z1812,Z5614,Z1812,Z1812⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6302,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z247,Z3651,Z7132,Z247⟩,⟨Z1145,(R Z4954 u76 76),Z1145,Z1145⟩,⟨Z1989,(R Z5768 u106 106),Z1989,Z1989⟩,⟨(R u40 Z2865 40),(R Z6524 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,Z7279,(R u65 Z449 65)⟩,⟨Z1355,(R Z5085 u86 86),Z1355,Z1355⟩,⟨(R Z2211 u47 47),(R Z5988 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3100,(R Z6727 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z689,Z4510,(R Z7640 u116 116),Z689⟩,⟨(R Z1521 u26 26),(R (R Z5364 u86 86) u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2344,Z6134,Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z6857 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7023,(R u65 Z67 65)⟩,⟨(R Z889 u26 26),Z4860,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1832,Z5661,Z1832,Z1832⟩,⟨(R Z2645 u116 116),Z6402,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3719,Z7169,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5000 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2040 40),(R (R Z5796 u102 102) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2952 113),Z6570,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4018,Z7352,(R u15 Z518 15)⟩,⟨Z1400,(R Z5141 u106 106),Z1400,Z1400⟩,⟨Z2241,(R Z6026 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3137 63),(R Z6747 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z709,(R (R Z4593 u102 102) u106 106),Z7673,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5387 u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,Z6174,Z2365,Z2365⟩,⟨(R u127 Z3292 127),Z6896,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7052,(R u65 Z127 65)⟩,⟨(R u84 Z998 84),Z4880,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1874,(R Z5708 u102 102),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6446,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3767,Z7217,(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),(R Z5019 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2108,Z5835,Z2108,Z2108⟩,⟨(R u90 Z2998 90),(R Z6618 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z579,Z4146,Z7433,Z579⟩,⟨Z1447,(R Z5164 u102 102),Z1447,Z1447⟩,⟨Z2258,Z6062,Z2258,Z2258⟩,⟨Z3189,(R Z6785 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z728 15),(R Z4740 u76 76),Z7708,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6214,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3351,Z6916,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,Z6971,(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R Z4786 u86 86),Z7759,(R u15 Z759 15)⟩,⟨Z1783,(R Z5591 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2536 113),Z6264,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3618,Z7114,(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R Z4937 u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1928 40),Z5750,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2826 63),Z6494,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,Z7249,(R u1 Z414 1)⟩,⟨(R u90 Z1332 90),(R Z5044 u76 76),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2150,(R Z5960 u68 68),Z2150,Z2150⟩,⟨Z3068,Z6700,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4327,(R Z7585 u116 116),(R u79 Z658 79)⟩,⟨Z1499,(R (R Z5345 u86 86) u106 106),Z1499,Z1499⟩,⟨Z2314,Z6108,Z2314,Z2314⟩,⟨(R u63 Z3237 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z6993,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4838,Z7836,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z5623 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2577 113),Z6312,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z262,Z3666,Z7144,Z262⟩,⟨(R u88 Z1156 88),(R Z4964 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2019,Z5776,Z2019,Z2019⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6538,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z463,(R Z3911 u86 86),Z7286,Z463⟩,⟨Z1367,Z5116,Z1367,Z1367⟩,⟨Z2218,(R Z5996 u68 68),Z2218,Z2218⟩,⟨Z3110,(R Z6732 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z693,Z4542,Z7646,Z693⟩,⟨Z1530,(R Z5372 u86 86),Z1530,Z1530⟩,⟨(R u48 Z2349 48),Z6146,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3261 127),(R Z6870 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R Z7028 u116 116),(R u65 Z71 65)⟩,⟨Z934,Z4866,Z934,Z934⟩,⟨(R u40 Z1836 40),Z5669,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2671 u20 20),Z6414,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z305 15),Z3737,Z7177,(R u15 Z305 15)⟩,⟨Z1235,(R Z5004 u76 76),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z5801 u102 102) u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2958 113),Z6582,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4058 u76 76) u86 86),Z7366,(R u15 Z529 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5147,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2245,Z6034,Z2245,Z2245⟩,⟨(R u127 Z3151 127),(R Z6753 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,(R Z4621 u106 106),(R Z7679 u116 116),Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5394 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2384,Z6186,Z2384,Z2384⟩,⟨(R u127 Z3299 127),Z6901,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3581,Z7060,(R Z139 u68 68)⟩,⟨Z1023,(R Z4886 u106 106),Z1023,Z1023⟩,⟨Z1887,Z5712,Z1887,Z1887⟩,⟨(R u113 Z2743 113),Z6454,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z349,Z3794,Z7223,Z349⟩,⟨(R u90 Z1316 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2133 u106 106),(R Z5842 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z3009 90),Z6656,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z585,(R Z4255 u86 86),Z7439,Z585⟩,⟨Z1464,Z5169,Z1464,Z1464⟩,⟨Z2262,Z6070,Z2262,Z2262⟩,⟨Z3200,(R Z6807 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4744 u76 76) u106 106),Z7719,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6222 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z6976,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z4790 u86 86) u102 102),Z7765,(R u15 Z763 15)⟩,⟨Z1789,Z5598,Z1789,Z1789⟩,⟨Z2541,Z6276,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7119,(R u65 Z226 65)⟩,⟨Z1081,(R (R Z4942 u76 76) u86 86),Z1081,Z1081⟩,⟨(R u40 Z1935 40),(R Z5756 u102 102),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2841 127),Z6502,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R Z7254 u116 116),(R u1 Z424 1)⟩,⟨(R u90 Z1336 90),(R Z5054 u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2154,(R Z5966 u68 68),Z2154,Z2154⟩,⟨Z3082,(R Z6714 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z676,Z4432,Z7611,Z676⟩,⟨Z1504,(R Z5352 u86 86),Z1504,Z1504⟩,⟨Z2327,Z6120,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z6843 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7000,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4849,(R Z7843 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨(R u49 Z2597 49),Z6326,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z268,Z3690,Z7158,Z268⟩,⟨(R u88 Z1162 88),(R Z4983 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),Z5787,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),Z6549,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3978,Z7295,(R Z483 u26 26)⟩,⟨Z1383,Z5128,Z1383,Z1383⟩,⟨Z2225,(R Z6008 u68 68),Z2225,Z2225⟩,⟨(R Z3119 u116 116),(R Z6737 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z697,(R Z4556 u102 102),Z7651,Z697⟩,⟨(R u90 Z1538 90),(R Z5376 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2355,Z6154,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z6877 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,(R Z7035 u116 116),(R u1 Z90 1)⟩,⟨(R u84 Z948 84),(R Z4870 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5678 u102 102),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2712 49),Z6426,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3758,Z7190,(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),(R Z5010 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5810 u102 102),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2977,(R Z6590 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4086 u76 76) u102 102),Z7388,(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5154,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u48 Z2249 48),Z6042,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3162 127),(R Z6760 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R Z4654 u106 106),Z7689,Z717⟩,⟨(R Z1628 u24 24),(R (R Z5402 u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6194,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3319,Z6906,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3589,Z7071,(R Z164 u20 20)⟩,⟨Z1031,Z4897,Z1031,Z1031⟩,⟨Z1896,(R Z5717 u102 102),Z1896,Z1896⟩,⟨(R u118 Z2790 118),Z6462,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u40 Z360 40),Z3823,Z7228,(R u40 Z360 40)⟩,⟨(R u90 Z1320 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2138,(R Z5852 u106 106),Z2138,Z2138⟩,⟨(R u63 Z3024 63),(R Z6664 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4267 u86 86),Z7452,Z618⟩,⟨Z1471,(R Z5177 u106 106),Z1471,Z1471⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6082,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3211 118),(R Z6820 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4752 u86 86),Z7726,(R u79 Z746 79)⟩,⟨Z1733,(R Z5457 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z6933,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z6942,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4760,(R Z7738 u116 116),(R u79 Z751 79)⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨(R u113 Z2529 113),Z6250,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3596,Z7106,(R u1 Z199 1)⟩,⟨Z1044,(R (R Z4912 u76 76) u102 102),Z1044,Z1044⟩,⟨(R Z1918 u102 102),(R Z5723 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6476,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3842,(R Z7235 u116 116),(R Z374 u24 24)⟩,⟨(R u90 Z1325 90),(R Z5034 u76 76),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2143,Z5922,Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6678 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z643,(R (R Z4286 u86 86) u106 106),Z7479,Z643⟩,⟨Z1482,(R Z5315 u86 86),Z1482,Z1482⟩,⟨Z2300,(R Z6092 u116 116),Z2300,Z2300⟩,⟨(R u118 Z3220 118),(R Z6828 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3462,Z6982,(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4797 u86 86),(R Z7805 u116 116),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1800,Z5607,Z1800,Z1800⟩,⟨(R u49 Z2550 49),Z6290,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,(R Z7125 u116 116),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4950 u76 76) u86 86),Z1129,Z1129⟩,⟨(R u40 Z1978 40),Z5762,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2852 127),Z6518,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7268,(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5079 u86 86) u102 102),Z1341,Z1341⟩,⟨Z2203,(R Z5982 u68 68),Z2203,Z2203⟩,⟨Z3091,(R Z6721 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z685,(R Z4478 u102 102),Z7634,Z685⟩,⟨Z1515,(R Z5361 u86 86),Z1515,Z1515⟩,⟨Z2340,Z6128,Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R Z6852 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7013 u116 116),(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4857,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1829 40),(R Z5654 u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2634 113),(R Z6338 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z284,Z3704,(R Z7164 u116 116),Z284⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4993 u76 76) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2037 40),(R Z5793 u102 102),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2943 113),(R Z6560 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4008,Z7338,Z512⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨Z2237,(R Z6016 u68 68),Z2237,Z2237⟩,⟨Z3124,(R Z6743 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z706,Z4580,Z7659,Z706⟩,⟨Z1553,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1553,Z1553⟩,⟨(R u48 Z2362 48),Z6168,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3273 63),Z6889,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,Z7047,(R u1 Z103 1)⟩,⟨Z961,(R Z4876 u106 106),Z961,Z961⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5701,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2724 u54 54),(R Z6438 u116 116),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7199 u116 116),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R Z5015 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2096,(R Z5820 u106 106),Z2096,Z2096⟩,⟨(R Z2991 u26 26),Z6610,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z567,(R Z4118 u76 76),Z7428,Z567⟩,⟨(R u90 Z1433 90),(R Z5160 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u48 Z2254 48),Z6056,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3175,(R Z6775 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z722,(R Z4733 u76 76),(R Z7702 u116 116),Z722⟩,⟨(R u88 Z1649 88),(R Z5415 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6204,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z6912,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z6960,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4766,Z7755,(R u79 Z755 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5494,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2533 113),Z6258,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,Z7110,(R u1 Z207 1)⟩,⟨Z1064,(R Z4918 u76 76),Z1064,Z1064⟩,⟨Z1923,(R Z5733 u106 106),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6484 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3849,Z7244,Z406⟩,⟨(R u90 Z1329 90),(R (R Z5039 u76 76) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2147,(R Z5956 u68 68),Z2147,Z2147⟩,⟨(R u127 Z3061 127),(R Z6690 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4307 u86 86),(R Z7487 u116 116),(R u79 Z648 79)⟩,⟨Z1495,(R Z5341 u86 86),Z1495,Z1495⟩,⟨Z2304,Z6102,Z2304,Z2304⟩,⟨Z3226,(R Z6833 u68 68),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z6989 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4829 u102 102),(R Z7816 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6304,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z251,Z3661,Z7133,Z251⟩,⟨(R Z1151 u24 24),(R Z4955 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2003 u47 47),(R Z5771 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u40 Z2876 40),Z6532,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3883,Z7282,(R u65 Z450 65)⟩,⟨Z1356,(R Z5086 u86 86),Z1356,Z1356⟩,⟨(R Z2212 u47 47),(R Z5990 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3101,(R (R Z6728 u68 68) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z690,(R Z4518 u102 102),Z7642,Z690⟩,⟨(R Z1522 u26 26),(R (R Z5366 u86 86) u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z6858 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R Z7024 u116 116),(R u65 Z68 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4861 u106 106),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1833,Z5662,Z1833,Z1833⟩,⟨Z2655,Z6406,Z2655,Z2655⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3722,(R Z7171 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5001 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R Z5797 u102 102) u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2953 113),Z6572,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4030,Z7356,(R u15 Z519 15)⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨Z2242,(R Z6028 u68 68),Z2242,Z2242⟩,⟨(R u63 Z3138 63),(R Z6749 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z710,(R (R Z4594 u102 102) u106 106),Z7674,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5388 u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,Z6176,Z2366,Z2366⟩,⟨(R u127 Z3294 127),Z6897,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,Z7056,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4881,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1881,Z5709,Z1881,Z1881⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6448,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,Z7218,(R u79 Z343 79)⟩,⟨Z1274,(R Z5020 u76 76),Z1274,Z1274⟩,⟨Z2128,Z5836,Z2128,Z2128⟩,⟨Z3002,(R Z6620 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z580,(R Z4154 u102 102),Z7434,Z580⟩,⟨Z1452,(R Z5165 u106 106),Z1452,Z1452⟩,⟨(R u48 Z2259 48),Z6064,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3190,(R Z6788 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z731 15),(R Z4741 u76 76),(R Z7709 u116 116),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6216,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,Z6972,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4787 u86 86),(R Z7760 u116 116),(R u15 Z760 15)⟩,⟨Z1785,Z5595,Z1785,Z1785⟩,⟨(R u113 Z2537 113),Z6270,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z218,Z3619,(R Z7115 u116 116),Z218⟩,⟨(R Z1072 u86 86),(R (R Z4939 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,Z5752,Z1929,Z1929⟩,⟨(R u127 Z2834 127),Z6496,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7251,(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),(R Z5045 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2151,(R Z5961 u68 68),Z2151,Z2151⟩,⟨Z3071,(R Z6706 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),(R Z4334 u102 102),Z7587,(R u79 Z659 79)⟩,⟨Z1500,(R Z5349 u86 86),Z1500,Z1500⟩,⟨(R Z2318 u47 47),Z6110,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3238 63),(R Z6838 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z6996,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4840 u102 102),(R Z7837 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R Z5624 u102 102),Z1818,Z1818⟩,⟨Z2594,Z6314,Z2594,Z2594⟩⟩,⟨⟨Z263,Z3668,Z7147,Z263⟩,⟨(R u88 Z1158 88),(R Z4979 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5777,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6540,Z2912,Z2912⟩⟩,⟨⟨Z470,Z3927,(R Z7287 u116 116),Z470⟩,⟨Z1369,(R Z5118 u102 102),Z1369,Z1369⟩,⟨Z2219,(R Z5998 u68 68),Z2219,Z2219⟩,⟨Z3113,(R Z6733 u68 68),Z3113,Z3113⟩⟩,⟨⟨Z694,Z4544,Z7647,Z694⟩,⟨(R u90 Z1532 90),(R (R Z5373 u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u48 Z2350 48),Z6148,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3263 127),(R Z6873 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3539,Z7030,(R Z87 u68 68)⟩,⟨Z935,Z4867,Z935,Z935⟩,⟨(R u40 Z1837 40),Z5670,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2672 u20 20),Z6416,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,Z7180,(R u15 Z308 15)⟩,⟨Z1247,(R Z5006 u76 76),Z1247,Z1247⟩,⟨(R u40 Z2046 40),(R Z5805 u102 102),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2961,Z6584,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4059 u76 76) u86 86),Z7372,(R u15 Z530 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5148 u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2246,Z6036,Z2246,Z2246⟩,⟨(R u127 Z3152 127),(R Z6754 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,Z4638,Z7681,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5398 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6188,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R Z3316 u112 112),Z6902,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z159,Z3582,Z7062,Z159⟩,⟨Z1025,(R Z4888 u106 106),Z1025,Z1025⟩,⟨Z1891,Z5714,Z1891,Z1891⟩,⟨(R u113 Z2744 113),Z6456,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z353,Z3799,(R Z7224 u116 116),Z353⟩,⟨(R u90 Z1317 90),(R (R Z5024 u76 76) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2134 u106 106),(R Z5844 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z6658,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z587,(R Z4262 u86 86),Z7440,Z587⟩,⟨Z1465,(R Z5173 u106 106),Z1465,Z1465⟩,⟨Z2276,Z6072,Z2276,Z2276⟩,⟨(R Z3201 u54 54),(R Z6817 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4745 u76 76),Z7722,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6224 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z6927,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z6977,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4791 u86 86),(R Z7767 u116 116),(R u15 Z764 15)⟩,⟨Z1796,(R Z5599 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2543 49),Z6278,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7120,(R u65 Z227 65)⟩,⟨Z1082,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1082,Z1082⟩,⟨(R u40 Z1937 40),(R Z5758 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2846 127),Z6510,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,Z7256,(R u1 Z426 1)⟩,⟨(R u90 Z1337 90),(R Z5075 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2155,(R Z5968 u68 68),Z2155,Z2155⟩,⟨Z3085,(R Z6715 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z677,Z4460,Z7626,Z677⟩,⟨Z1508,(R Z5353 u86 86),Z1508,Z1508⟩,⟨Z2329,Z6121,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z6844 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7006 u116 116),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4850 u102 102),Z7845,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1824 40),(R Z5636 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2598 49),Z6328,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z269,Z3696,Z7159,Z269⟩,⟨Z1171,(R (R Z4984 u76 76) u106 106),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5788,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u49 Z2929 49),Z6552,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3986 u86 86),Z7296,(R Z484 u26 26)⟩,⟨Z1387,(R Z5129 u102 102),Z1387,Z1387⟩,⟨Z2229,(R Z6010 u68 68),Z2229,Z2229⟩,⟨Z3120,(R Z6738 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z702,Z4560,Z7654,Z702⟩,⟨(R u90 Z1539 90),(R Z5379 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2358,Z6156,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z7041,(R u1 Z91 1)⟩,⟨(R u84 Z949 84),(R Z4871 u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5679 u102 102),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2713 49),Z6428,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3759,Z7191,(R u15 Z317 15)⟩,⟨(R Z1257 u26 26),(R Z5011 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u40 Z2053 40),(R Z5814 u102 102),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2986,(R Z6592 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4096 u76 76) u106 106),Z7412,(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z5156,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2250,Z6044,Z2250,Z2250⟩,⟨(R u127 Z3163 127),(R Z6763 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4665 u106 106),Z7692,Z718⟩,⟨Z1629,(R Z5405 u86 86),Z1629,Z1629⟩,⟨(R (R Z2399 u102 102) u106 106),Z6196,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3320,Z6907,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3591,Z7077,(R Z165 u20 20)⟩,⟨Z1032,Z4901,Z1032,Z1032⟩,⟨Z1897,(R (R Z5718 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6464,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z364,Z3826,Z7229,Z364⟩,⟨(R u90 Z1321 90),(R (R Z5029 u76 76) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2139,Z5855,Z2139,Z2139⟩,⟨(R u63 Z3025 63),Z6670,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4270 u86 86),Z7457,(R u15 Z621 15)⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨(R (R Z2292 u76 76) u106 106),Z6084,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u118 Z3212 118),(R Z6823 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4756,(R Z7727 u116 116),(R u79 Z747 79)⟩,⟨Z1734,Z5462,Z1734,Z1734⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z6935,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R Z6943 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R Z4761 u106 106),Z7743,(R u79 Z752 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5474 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2530 113),Z6252,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3602,Z7107,(R u1 Z200 1)⟩,⟨Z1045,(R Z4913 u76 76),Z1045,Z1045⟩,⟨(R Z1919 u102 102),(R Z5724 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6478,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3843,Z7237,(R u88 Z382 88)⟩,⟨(R u90 Z1326 90),(R Z5035 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2144,Z5930,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z6680 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4290 u86 86),Z7482,(R u79 Z645 79)⟩,⟨Z1491,(R Z5316 u86 86),Z1491,Z1491⟩,⟨Z2301,Z6097,Z2301,Z2301⟩,⟨(R u118 Z3221 118),(R Z6829 u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,Z6984,(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R Z4798 u86 86),Z7808,(R u79 Z786 79)⟩,⟨Z1808,Z5609,Z1808,Z1808⟩,⟨(R u49 Z2551 49),Z6292,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,Z7127,(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4951 u76 76) u86 86),Z1141,Z1141⟩,⟨(R u40 Z1983 40),Z5765,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2855,Z6520,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R Z7269 u116 116),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5081 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2204,(R Z5984 u68 68),Z2204,Z2204⟩,⟨Z3094,(R Z6722 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z686,Z4482,Z7637,Z686⟩,⟨Z1516,(R Z5362 u86 86),Z1516,Z1516⟩,⟨Z2342,Z6130,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z7015,(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4858,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1830 40),(R Z5656 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2635 113),(R Z6340 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3706,Z7166,(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5794 u102 102),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4012,Z7349,(R u15 Z513 15)⟩,⟨Z1393,Z5138,Z1393,Z1393⟩,⟨Z2238,(R (R Z6018 u68 68) u116 116),Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z6744 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,Z4584,Z7662,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5384 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2363 48),Z6170,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6890,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,Z7048,(R u1 Z104 1)⟩,⟨Z969,Z4877,Z969,Z969⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6440 u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,Z7215,(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),(R Z5016 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2104,(R Z5821 u106 106),Z2104,Z2104⟩,⟨Z2992,Z6612,Z2992,Z2992⟩⟩,⟨⟨Z573,(R Z4126 u86 86),Z7429,Z573⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5162 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u48 Z2255 48),Z6058,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3177,(R Z6781 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z723,(R (R Z4735 u76 76) u86 86),Z7704,Z723⟩,⟨Z1655,(R Z5416 u86 86),Z1655,Z1655⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6210,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3326,Z6913,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3432,Z6967,(R u1 Z11 1)⟩,⟨(R u79 Z757 79),Z4767,(R Z7756 u116 116),(R u79 Z757 79)⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z6260,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3616,Z7112,(R u1 Z211 1)⟩,⟨Z1065,(R Z4919 u76 76),Z1065,Z1065⟩,⟨(R u40 Z1925 40),(R Z5736 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2820 63),Z6490,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R Z7245 u116 116),(R u1 Z408 1)⟩,⟨(R u90 Z1330 90),(R (R Z5040 u76 76) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2148,(R Z5957 u68 68),Z2148,Z2148⟩,⟨(R u127 Z3062 127),(R Z6692 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4308 u86 86),Z7573,(R u79 Z656 79)⟩,⟨Z1496,(R Z5342 u86 86),Z1496,Z1496⟩,⟨Z2312,Z6104,Z2312,Z2312⟩,⟨(R u63 Z3232 63),(R Z6834 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z6991,(R u65 Z31 65)⟩,⟨Z811,(R Z4831 u106 106),Z7833,Z811⟩,⟨Z1814,(R Z5617 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2575 113),Z6306,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z255,Z3663,(R Z7134 u116 116),Z255⟩,⟨(R Z1153 u24 24),(R Z4956 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,(R Z5772 u106 106),Z2015,Z2015⟩,⟨(R (R Z2881 u24 24) u54 54),Z6534,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7283,(R u65 Z452 65)⟩,⟨Z1364,(R Z5087 u86 86),Z1364,Z1364⟩,⟨(R Z2214 u47 47),(R Z5992 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3107,(R Z6730 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z691,Z4524,Z7643,Z691⟩,⟨(R Z1525 u26 26),(R Z5370 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2347,Z6138,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z6862 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,Z7026,(R u65 Z69 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4863,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1834,(R Z5663 u102 102),Z1834,Z1834⟩,⟨(R Z2669 u20 20),Z6410,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3724,Z7173,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R Z5002 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2043 40),(R (R Z5799 u102 102) u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2955 113),Z6578,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4038,Z7357,(R u15 Z524 15)⟩,⟨Z1404,Z5145,Z1404,Z1404⟩,⟨(R u48 Z2243 48),Z6030,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3139 63),(R Z6751 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z711,(R Z4610 u102 102),Z7677,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5389 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2367,Z6182,Z2367,Z2367⟩,⟨(R u127 Z3295 127),(R Z6898 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,Z7057,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4883 u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1885,(R Z5710 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6450,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,Z7219,(R u79 Z344 79)⟩,⟨Z1287,(R (R Z5021 u76 76) u102 102),Z1287,Z1287⟩,⟨(R Z2130 u106 106),(R Z5838 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3004 90),Z6628,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z581,(R Z4162 u106 106),Z7435,Z581⟩,⟨Z1453,Z5166,Z1453,Z1453⟩,⟨(R u48 Z2260 48),Z6066,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3196,(R Z6789 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4742 u76 76) u102 102),Z7711,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6218,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,Z6973,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4788 u86 86),Z7762,(R u15 Z761 15)⟩,⟨Z1786,Z5596,Z1786,Z1786⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z7117,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R Z4940 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,(R Z5753 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2837 127),Z6498,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3863,Z7252,(R u1 Z420 1)⟩,⟨(R u90 Z1334 90),(R Z5049 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2152,(R Z5962 u68 68),Z2152,Z2152⟩,⟨Z3073,(R Z6708 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z660 79),Z4423,Z7596,(R u79 Z660 79)⟩,⟨Z1502,(R Z5350 u86 86),Z1502,Z1502⟩,⟨(R Z2319 u47 47),Z6112,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6839 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z6997,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4847,Z7839,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1819 40),(R Z5625 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2595 49),Z6318,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z266,Z3670,(R Z7149 u116 116),Z266⟩,⟨(R u88 Z1159 88),(R Z4981 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),Z5780,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6546,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z472,(R Z3973 u76 76),Z7289,Z472⟩,⟨Z1381,Z5125,Z1381,Z1381⟩,⟨Z2223,(R Z6000 u68 68),Z2223,Z2223⟩,⟨Z3116,(R Z6735 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z695,Z4550,Z7648,Z695⟩,⟨(R u90 Z1533 90),(R Z5374 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u48 Z2351 48),Z6150,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3265 63),(R Z6874 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z7031 u116 116),Z88⟩,⟨(R Z940 u20 20),(R Z4868 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,Z5671,Z1838,Z1838⟩,⟨(R Z2673 u20 20),Z6418,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,Z7183,(R u15 Z309 15)⟩,⟨Z1248,(R Z5007 u76 76),Z1248,Z1248⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5808 u102 102),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2965,Z6586,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4060 u76 76) u86 86),Z7373,(R u15 Z531 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5149,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u48 Z2247 48),Z6038,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3153 127),(R Z6756 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,(R Z4652 u106 106),(R Z7682 u116 116),Z715⟩,⟨Z1606,(R (R Z5400 u86 86) u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6190,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3585,Z7067,(R Z162 u20 20)⟩,⟨Z1026,Z4892,Z1026,Z1026⟩,⟨Z1893,Z5715,Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z6458,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z354,Z3800,Z7226,Z354⟩,⟨(R u90 Z1318 90),(R (R Z5026 u76 76) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2135,(R Z5845 u106 106),Z2135,Z2135⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨Z588,(R Z4263 u86 86),(R Z7441 u116 116),Z588⟩,⟨Z1468,(R Z5175 u106 106),Z1468,Z1468⟩,⟨(R (R Z2289 u106 106) u112 112),Z6078,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3203 u54 54),(R Z6818 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4748 u76 76),Z7723,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6230,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3366,Z6928,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z6978,(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z4792 u86 86) u106 106),Z7771,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1797,Z5600,Z1797,Z1797⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7122,(R u65 Z232 65)⟩,⟨Z1084,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1084,Z1084⟩,⟨(R u40 Z1939 40),(R Z5759 u102 102),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2847 127),Z6512,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7261,(R u65 Z434 65)⟩,⟨(R u90 Z1338 90),(R Z5076 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2156,(R Z5970 u68 68),Z2156,Z2156⟩,⟨Z3086,(R Z6716 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z680,Z4466,Z7629,Z680⟩,⟨Z1509,(R (R Z5354 u86 86) u102 102),Z1509,Z1509⟩,⟨Z2330,Z6122,Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z7008,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4851,(R Z7850 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1825 40),(R Z5637 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2610 49),Z6330,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z270,Z3697,(R Z7160 u116 116),Z270⟩,⟨Z1181,(R Z4988 u76 76),Z1181,Z1181⟩,⟨(R u40 Z2033 40),(R (R Z5789 u102 102) u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u49 Z2930 49),Z6554,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3990,Z7306,(R u90 Z491 90)⟩,⟨Z1388,(R Z5131 u106 106),Z1388,Z1388⟩,⟨Z2230,(R Z6012 u68 68),Z2230,Z2230⟩,⟨(R Z3121 u116 116),(R Z6739 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z703,(R Z4562 u106 106),Z7655,Z703⟩,⟨Z1542,(R Z5380 u86 86),Z1542,Z1542⟩,⟨(R u48 Z2359 48),(R Z6158 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6880 u68 68),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,Z7042,(R u1 Z92 1)⟩,⟨(R u84 Z950 84),(R Z4873 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5682,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2717 49),Z6430,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3760,Z7192,(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R (R Z5012 u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2083,(R Z5816 u102 102),Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6598,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4098 u76 76),Z7422,(R u79 Z556 79)⟩,⟨(R u84 Z1425 84),(R Z5157 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2251,Z6050,Z2251,Z2251⟩,⟨(R u127 Z3164 127),(R Z6767 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4668 u106 106),Z7693,Z719⟩,⟨(R Z1630 u24 24),(R Z5406 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6198,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3321,Z6908,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3593,Z7081,(R Z166 u20 20)⟩,⟨Z1038,(R Z4908 u76 76),Z1038,Z1038⟩,⟨Z1911,(R Z5719 u102 102),Z1911,Z1911⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6470,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u40 Z366 40),Z3829,Z7230,(R u40 Z366 40)⟩,⟨(R u90 Z1322 90),(R Z5030 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2140,Z5882,Z2140,Z2140⟩,⟨(R u63 Z3037 63),Z6672,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4271 u86 86),Z7460,(R u15 Z622 15)⟩,⟨Z1479,Z5190,Z1479,Z1479⟩,⟨(R (R Z2293 u76 76) u112 112),Z6086,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u118 Z3214 118),(R Z6824 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4757,Z7729,(R u79 Z748 79)⟩,⟨Z1735,Z5463,Z1735,Z1735⟩,⟨(R u113 Z2526 113),Z6244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z6936,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34779 ok34779)
