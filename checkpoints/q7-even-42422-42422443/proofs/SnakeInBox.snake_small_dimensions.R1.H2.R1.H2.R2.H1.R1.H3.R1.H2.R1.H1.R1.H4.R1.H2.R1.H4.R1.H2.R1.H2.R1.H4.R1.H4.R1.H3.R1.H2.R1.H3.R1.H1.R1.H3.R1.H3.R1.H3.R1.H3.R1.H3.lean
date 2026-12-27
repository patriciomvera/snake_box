import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s28941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297594512916496) (lf 120952453562404) (lf 57349)) (node (lf 57727112241161) (lf 7600959357463881646096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 7379535399074901999670) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 108858631249990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 109960827576452) (lf 1080971123422527516) (lf 7748515307749944885286) (lf 109960827576452)) (node (lf 64325524332597) (lf 102260219002904) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415303) (lf 7896134315027861192776) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719069) (lf 990866690986508296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85771907383428) (lf 1135014320695902262) (lf 8117540271112959230008) (lf 85771907383428)) (node (lf 35738222026781) (lf 7896071240443822080028) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 105012487749640) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277083) (lf 8117513223126915891208) (lf 3277083) (lf 3277083))) (node (node (lf 188431) (lf 1135030264486920288) (lf 972888577166475338) (lf 188431)) (node (lf 7896134315035445444742) (lf 117653516222504) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 105014501015590) (lf 16443547845) (lf 16443547845)) (node (lf 3391829) (lf 7748515297854340235284) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 1080953530431176720) (lf 111057654333476) (lf 1335435)) (node (lf 61026049810471) (lf 8043744265628499492880) (lf 61026049810471) (lf 61026049810471)) (node (lf 925713) (lf 1135007169977679926) (lf 925713) (lf 925713)) (node (lf 2023667) (lf 990907373118521426) (lf 2023667) (lf 2023667))) (node (node (lf 85771571773572) (lf 119857706909736) (lf 91266713714726) (lf 85771571773572)) (node (lf 1499191) (lf 113255335444504) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 8855446071655795523656) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 801715503818424328) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 105564055699520) (lf 107759387836476) (lf 48929945329673)) (node (lf 516151) (lf 963856087936303132) (lf 516151) (lf 516151)) (node (lf 778319) (lf 74774039224328) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 828743699055018004) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 6862891436130552741904) (lf 120953527664732) (lf 1318945)) (node (lf 4899512329) (lf 8265042160611307880494) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040680) (lf 118760074313770) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 109964249595928) (lf 134148204101668) (lf 1613957)) (node (lf 32439284441139) (lf 963856087935844376) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 9298059835337991585850) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753999134936) (lf 122610311331932) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 9731956873) (lf 95668451049518) (lf 9002893911361545863218) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 1135030259721961496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1080981565829988436) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 7453313342881852227592) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 1135017068199903304) (lf 120953259130940) (lf 10537361547)) (node (lf 1597507) (lf 864790088797028392) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 990896931314827284) (lf 942181) (lf 942181)) (node (lf 3211577) (lf 9002758786880050085908) (lf 3211577) (lf 3211577))) (node (node (lf 15101075617) (lf 1008885487810969616) (lf 15101075617) (lf 15101075617)) (node (lf 118760746303624) (lf 7379535397975390371892) (lf 118760746303624) (lf 118760746303624)) (node (lf 7449731119) (lf 105015709335608) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 91262283989028) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 9002812839971183280166) (lf 1122313)) (node (lf 8929043885775664726162) (lf 864790088797028376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076821) (lf 7896134310629814681664) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846250203) (lf 7748299118475156291592) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 1008913530995081268) (lf 1098979471933276216) (lf 14161207443)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057755) (lf 105012488036360) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 7305793433487435923464) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038606868) (lf 131954482479188) (lf 9002956971651933814852) (lf 10478164998020038606868)) (node (lf 125357547602052) (lf 1080966172666970152) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925283) (lf 111063492804644) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 7748461254658811691028) (lf 3293509) (lf 3293509))) (node (node (lf 30239724199943) (lf 7379517363785671557136) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315480645) (lf 8855337974269622157364) (lf 7315480645) (lf 7315480645)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251)) (node (lf 3219847) (lf 882803388063301668) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 837759150552727568) (lf 891820483057057828) (lf 155659)) (node (lf 57728185999369) (lf 8855337954478412857360) (lf 57728185999369) (lf 57728185999369)) (node (lf 647185) (lf 7379562420672666271798) (lf 647185) (lf 647185)) (node (lf 112434676543674628493180980) (lf 945866978798223434) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171595) (lf 107214061027368) (lf 882796793678037030) (lf 1171595)) (node (lf 33538661720085) (lf 900825483422728216) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 9298086864632337252424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754468946140) (lf 747672307753074696) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 98966516703364) (lf 927843788759089210) (lf 990893080071340088) (lf 98966516703364)) (node (lf 68723570860061) (lf 7600959364060951412764) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 891817738707189768) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473693) (lf 8117540244724680163336) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 837748699420622864) (lf 9003002010946742485066) (lf 1319067)) (node (lf 1646665) (lf 138546787287080) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 945860936248999974) (lf 7047274535) (lf 7047274535)) (node (lf 3408215) (lf 882786898073387028) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 107212852920344) (lf 990907372917112868) (lf 7158066364012550996100)) (node (lf 16040452239) (lf 8265123208911926280208) (lf 16040452239) (lf 16040452239)) (node (lf 7584096273) (lf 8855446061760190873654) (lf 7584096273) (lf 7584096273)) (node (lf 16577880279) (lf 115455969452114) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 131952334995496) (lf 107759119401002) (lf 3154239499)) (node (lf 93694038668630720082395158) (lf 1080977167783411736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 981897974504915022) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105535) (lf 990866690986557448) (lf 2105535) (lf 2105535))) (node (node (lf 84628054144109948558278664) (lf 1008913531800387648) (lf 990902974870536252) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 1134992876326518812) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 860278798225293332) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 945837291111481364) (lf 3162411) (lf 3162411))) (node (node (lf 6509830173) (lf 702640712344371216) (lf 6509830173) (lf 6509830173)) (node (lf 7047159881) (lf 1008901980485746734) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960214593576) (lf 882803389875388466) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3490145) (lf 945837292856688660) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 117660831105048) (lf 909818389160345638) (lf 4764803079)) (node (lf 92487031319406406334308386) (lf 98959536488472) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076883) (lf 1135009369000935482) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753998905528) (lf 7248609375) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1319057) (lf 1080959579020197934) (lf 9002983983354093436978) (lf 1319057)) (node (lf 35737953558581) (lf 864776894657396764) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 1080987063388209236) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 828737105206640648) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 981897979403911246) (lf 134148204068924) (lf 14698111123)) (node (lf 680003) (lf 1008905279020367912) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 81371108990996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326269) (lf 801722101559345172) (lf 3326269) (lf 3326269))) (node (node (lf 319523) (lf 8264925050528321617936) (lf 319523) (lf 319523)) (node (lf 7181262859) (lf 8855274923874838855732) (lf 7181262859) (lf 7181262859)) (node (lf 16175194287) (lf 1098983324787834936) (lf 16175194287) (lf 16175194287)) (node (lf 3260781) (lf 882796790993436708) (lf 3260781) (lf 3260781)))) (node (node (node (lf 40134926016521) (lf 900809546141335580) (lf 8117396146029278461990) (lf 40134926016521)) (node (lf 33538930286643) (lf 1008905279020367896) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045637) (lf 963875879145603136) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 666607518889443336) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 837769597188259894) (lf 7969876246530466807864) (lf 7748434236364146507923)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 105015709261880) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457291) (lf 8117450172732132589576) (lf 3457291) (lf 3457291))) (node (node (lf 14832345243) (lf 981902379597906006) (lf 9002983993249698086980) (lf 14832345243)) (node (lf 98530627489893313900199942) (lf 105558753935400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 118753631862820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 828743702544842772) (lf 3227975) (lf 3227975))) (node (node (lf 127005338427527) (lf 7379535378184181071888) (lf 127005338427527) (lf 127005338427527)) (node (lf 893021) (lf 8855364995867386429492) (lf 893021) (lf 893021)) (node (lf 7718199347) (lf 972885278027612228) (lf 7718199347) (lf 7718199347)) (node (lf 3539325) (lf 97863783039012) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 927831143100301328) (lf 990899676335603748) (lf 1204357)) (node (lf 32438747488267) (lf 8265069165716397735952) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096335) (lf 9298023804341949300790) (lf 7584096335) (lf 7584096335)) (node (lf 16980549861) (lf 111063493050442) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624369291) (lf 102265520603176) (lf 909818391442309158) (lf 13624369291)) (node (lf 101716973740181) (lf 1080969471201902616) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1080973869248577608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 7231871349203642138632) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1008908582051905594) (lf 1098979471933636664) (lf 5838921751)) (node (lf 68723570810909) (lf 8265042150715703230492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520860) (lf 945860934235734024) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440927) (lf 990866691792273416) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 79170474541072) (lf 9002984000946279481426) (lf 1269911)) (node (lf 5973286983) (lf 1080983764853276712) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 105014501376038) (lf 16040911015) (lf 16040911015)) (node (lf 3211609) (lf 8117459186528457113620) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630585349) (lf 107214061027352) (lf 118754235842596) (lf 4630585349)) (node (lf 1974447) (lf 9298239956233342550032) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 7896071256936496496698) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 118754235899992) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 810743601377476654) (lf 7969822200036403380274) (lf 11745222795)) (node (lf 101717107957911) (lf 131948912214040) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384969) (lf 8265105228598277226574) (lf 14564384969) (lf 14564384969)) (node (lf 2056383) (lf 7969795155348894924808) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107194376) (lf 927851487487967304) (lf 972892974139195452) (lf 84628054252200188107194376)) (node (lf 11806208975238779568160) (lf 8265123215508996046876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890961569) (lf 828743701672427540) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440943) (lf 81371108507668) (lf 3440943) (lf 3440943))) (node (node (lf 4362346513) (lf 9297861653864642740240) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125765) (lf 9298239972726016966702) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 97863783407666) (lf 16040943819) (lf 16040943819)) (node (lf 3195235) (lf 972858890620960788) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 138551552344088) (lf 91266713206822) (lf 11208302727)) (node (lf 100617462112403) (lf 109955994943512) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995625029) (lf 7600959383852160712768) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 134148204101727) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 878301994975412276) (lf 882806686598266936) (lf 5570207763)) (node (lf 35737953558553) (lf 1080949679992406044) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 8855419057754612645974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 891787497708158984) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 1080977173353726030) (lf 9002902928456405270596) (lf 8043618171440365453450)) (node (lf 1728707) (lf 900819985864507432) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 12818137124) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 7969795161945964691476) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 864790090139303988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 118753631862844) (lf 16040911023) (lf 16040911023)) (node (lf 3178869) (lf 990883183660941348) (lf 3178869) (lf 3178869)))) (node (node (node (lf 79791760605869319544422404) (lf 89620667334684) (lf 882796790993616934) (lf 79791760605869319544422404)) (node (lf 33538661834789) (lf 900819985864507416) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 8043744292016778559552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329366077) (lf 801715503818375176) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46732801155093) (lf 107214598209590) (lf 9002893914660080746552) (lf 46732801155093)) (node (lf 32439015923739) (lf 837755298235498524) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321749) (lf 118760074371160) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 7969885227341442498568) (lf 3277077) (lf 3277077))) (node (node (lf 14832345237) (lf 1135024764781297750) (lf 1098986069003403332) (lf 14832345237)) (node (lf 127007486189767) (lf 927851479636181032) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 6980100132) (lf 7047258181) (lf 7047258181)) (node (lf 3211601) (lf 909808493555843092) (lf 3211601) (lf 3211601))) (node (node (lf 1035923583015338118) (lf 9297996761853464100880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 1135006070466052148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 107759119622212) (lf 16443662515) (lf 16443662515)) (node (lf 109964249595939) (lf 972878680487821348) (lf 109964249595939) (lf 109964249595939))))) (node (node (node (node (lf 1204359) (lf 963877532305375248) (lf 972886377069330468) (lf 1204359)) (node (lf 10994736874783047434250) (lf 981863889644453904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 925769) (lf 8265042165009354391606) (lf 925769) (lf 925769)) (node (lf 1135041812513980596) (lf 1098989372571549770) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537279621) (lf 113262784528424) (lf 972868786225610790) (lf 10537279621)) (node (lf 101167217918100) (lf 963880277192015896) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106603545) (lf 8855401035659521736776) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007711) (lf 8117315064743311228936) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 900825489529700416) (lf 945863679390810172) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 7896134290838605381660) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1826911) (lf 990866691188293640) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 1098953083654569992) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 1080943082922508304) (lf 990910672525819992) (lf 1237135)) (node (lf 48933166964745) (lf 6862999539014284247086) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 1098983323579875366) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 7969903248337021779988) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122437) (lf 107214597963800) (lf 120953527566372) (lf 1122437)) (node (lf 1974417) (lf 837755296490422296) (lf 1974417) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 7600959380553625829434) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248985305) (lf 120959097700444) (lf 17248985305) (lf 17248985305))) (node (node (lf 13892968591) (lf 878304193596047406) (lf 990889780730888242) (lf 13892968591)) (node (lf 100617327796375) (lf 1080981565829988376) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 8855446074954330406990) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 9002812823478508863496) (lf 1958079) (lf 1958079))) (node (node (lf 6107144219) (lf 981894683016511560) (lf 1098993765584617532) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 9298239962830412316700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564941984) (lf 909808494965243924) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277107) (lf 7969741118750436147220) (lf 3277107) (lf 3277107))) (node (node (lf 12953329821) (lf 900799095143464976) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 819754093865517108) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389533805) (lf 882806688410271800) (lf 8389533805) (lf 8389533805)) (node (lf 3211625) (lf 9003001981259928535060) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 7453286337776762372134) (lf 11208417415)) (node (lf 102816619585683) (lf 131948911853592) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 8265042170506912530496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 6789068426640514777096) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 900827139937992756) (lf 972878680487854136) (lf 10403094675)) (node (lf 31339638497305) (lf 7084360458003596869660) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 9298239994716249522262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248821441) (lf 990866690986704904) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478020867438799962132) (lf 119857706909780) (lf 7969939303522319876164) (lf 10478020867438799962132)) (node (lf 125357748953282) (lf 1135007169977434152) (lf 125357748953282) (lf 125357748953282)) (node (lf 1892547) (lf 6375833636) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 828743699323617300) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 8264952072126085890064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614469) (lf 9298023803242437673012) (lf 614469) (lf 614469)) (node (lf 7584194665) (lf 12818677820) (lf 7584194665) (lf 7584194665)) (node (lf 3342709) (lf 4026875940) (lf 3342709) (lf 3342709)))) (node (node (node (lf 900799099506311300) (lf 981891931620196380) (lf 91266444918822) (lf 900799099506311300)) (node (lf 64324987412517) (lf 1080963973643681816) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 8855446067257749012544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 891787497707962376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840616371454885892) (lf 1008913531129298998) (lf 909828287046959160) (lf 83418980840616371454885892)) (node (lf 137451705688242) (lf 8855274910680699322396) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321693) (lf 105012487553032) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 8117477194329896861704) (lf 3408153) (lf 3408153))) (node (node (lf 778273) (lf 1135026963804553306) (lf 990900776921169990) (lf 778273)) (node (lf 127008023109831) (lf 1135017065582231592) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 134148203995172) (lf 7315693605) (lf 7315693605)) (node (lf 3195219) (lf 81370840268820) (lf 3195219) (lf 3195219))) (node (node (lf 22542605918217) (lf 7896071233846752313360) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 8855446060660679245876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 1098986074036666436) (lf 16846315699) (lf 16846315699)) (node (lf 878287698908119056) (lf 1098979471933243428) (lf 878287698908119056) (lf 878287698908119056)))))) (node (node (node (node (node (lf 90117) (lf 810737552788455440) (lf 6979813412) (lf 90117)) (node (lf 31338833158153) (lf 900799095949033488) (lf 31338833158153) (lf 31338833158153)) (node (lf 647241) (lf 837769591886659638) (lf 647241) (lf 647241)) (node (lf 13724936101522781798452) (lf 108864469827654) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2885902347) (lf 1134996726765027356) (lf 7969876236634862157862) (lf 2885902347)) (node (lf 31339638464533) (lf 963872580610506776) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 8043708267617806041160) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975708) (lf 74773770305544) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 98966516703378) (lf 864793393975787578) (lf 972878681561825336) (lf 98966516703378)) (node (lf 68723839311931) (lf 8265006121918684200988) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369885) (lf 74773166522376) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 945830695518486536) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 1135039058432458864) (lf 972888577434910794) (lf 778263)) (node (lf 8486430125394151096454) (lf 119852807913512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16376438980) (lf 882810541465698342) (lf 16376438980) (lf 16376438980)) (node (lf 3424597) (lf 7969876226739257507860) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 1080971122617221136) (lf 111057922768932) (lf 1597579)) (node (lf 11142328850567594819598) (lf 8265105194513416765456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096329) (lf 8265105215404137693238) (lf 7584096329) (lf 7584096329)) (node (lf 2023655) (lf 115461539561554) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 119859854393384) (lf 1098969576328986662) (lf 1171471)) (node (lf 31339772796967) (lf 963883575726948376) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332377) (lf 9298167929425630068808) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105591) (lf 828737101985300488) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 963875884313002048) (lf 1098986069003108412) (lf 48932092846101)) (node (lf 516143) (lf 981870486714220572) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 1098953083654496264) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 81367887282196) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 7084252365015470014480) (lf 1098999263142969436) (lf 2214830105)) (node (lf 57730333745221) (lf 8855337970971087274030) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 134153237332010) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375457) (lf 7969939277134040809492) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 113262784528408) (lf 801731996492840998) (lf 13221666949)) (node (lf 32439284424723) (lf 1008892084880637976) (lf 32439284424723) (lf 32439284424723)) (node (lf 981902380672499858) (lf 8265069188806141919290) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753999134904) (lf 1098999268176199772) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1187983) (lf 981880387217866798) (lf 7969939293626715226162) (lf 1187983)) (node (lf 9076653869361651826838) (lf 1135039055815114776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 1135024762163740756) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969249) (lf 7748461248061741924360) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 1135017070347386952) (lf 120953527566396) (lf 12550643867)) (node (lf 565315) (lf 900818886352863272) (lf 565315) (lf 565315)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 3359035) (lf 81367887331348) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453062800) (lf 1080943082922639376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118760746287240) (lf 837768492375031860) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175194347) (lf 101162049855544) (lf 16175194347) (lf 16175194347)) (node (lf 3178861) (lf 801731996492808228) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541666164743) (lf 837759151358033948) (lf 828753594928267302) (lf 22541666164743)) (node (lf 8929061900174174208146) (lf 900818886352863256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610181) (lf 8043708263219759530048) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846250171) (lf 7969660047360073564168) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 1080962877555081268) (lf 7305793459875714990136) (lf 12013756563)) (node (lf 12953526455) (lf 8855247889082935050268) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 105013293342740) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020239958036) (lf 138549404860500) (lf 8117540277710028996676) (lf 10478164998020239958036)) (node (lf 1630279) (lf 1135009369000722472) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 111057050353700) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 7969822183543728963604) (lf 3342661) (lf 3342661))) (node (node (lf 56628540203047) (lf 8264961079325340647440) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628107) (lf 9298059832039456702516) (lf 7315628107) (lf 7315628107)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219)) (node (lf 3391869) (lf 972875381952888868) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780748316999696) (lf 909834881834975268) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 9298059812248247402512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6510207049) (lf 864791189650931766) (lf 6510207049) (lf 6510207049)) (node (lf 13724936101521842143284) (lf 972888576562495562) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1269899) (lf 98966985670696) (lf 9002893904764476096550) (lf 1269899)) (node (lf 64325524299813) (lf 105558753935384) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191327264458147414166) (lf 963880277192114248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105000128732) (lf 6567788562548890320904) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1237015) (lf 102265520816186) (lf 990893080339775544) (lf 1237015)) (node (lf 35738221977629) (lf 900805693018800156) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 891787499385962504) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490077) (lf 972852293282758664) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 864770297587499024) (lf 1098989367538286666) (lf 1319063)) (node (lf 4899528773) (lf 1008923970718318632) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 972882534013272102) (lf 6912794663) (lf 6912794663)) (node (lf 3424599) (lf 9002893894868871446548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 10939072536) (lf 115455700910116) (lf 1089541)) (node (lf 1071961176664227982) (lf 8855419019271705673744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473472877395984) (lf 9298239977124063477814) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577880247) (lf 1098993770618060882) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 131954482479144) (lf 111057654333482) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 1135020364117164056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 1008919572671791182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056439) (lf 74773770354696) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 1080969474624847936) (lf 111057654333500) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 8043744272225569259548) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 105013292908564) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 972858889278357524) (lf 3244331) (lf 3244331))) (node (node (lf 2214797329) (lf 7895909104260166680592) (lf 2214797329) (lf 2214797329)) (node (lf 5973286921) (lf 1080959575597416494) (lf 5973286921) (lf 5973286921)) (node (lf 7315742795) (lf 972882534818578482) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 9002956945263654748180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 123156241842200) (lf 945847186716180518) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 100059182333976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 8265105217603160948794) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753864687800) (lf 134153237332072) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10805715081) (lf 1080971124630487086) (lf 9003001997752602951730) (lf 10805715081)) (node (lf 31339772813353) (lf 900805692213231644) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139035) (lf 1135030259721961556) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 828737105475076104) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 1008919577168183374) (lf 134148204101692) (lf 12550627467)) (node (lf 1614019) (lf 1080962874132037672) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7231925398996240449556) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 50033081278475) (lf 9297996781644673400884) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 107764957872188) (lf 16040943823) (lf 16040943823)) (node (lf 3285391) (lf 909818389160312868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 900827138327379996) (lf 828753597881057318) (lf 40134926082057)) (node (lf 31339638579237) (lf 1080962874132037656) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 1008911876090396736) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732019261) (lf 9002677715489687502856) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1220629) (lf 878304194132918326) (lf 8117450199120411656248) (lf 1220629)) (node (lf 33539064487979) (lf 819740899725983772) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 12818571324) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 882780300735184904) (lf 3375377) (lf 3375377))) (node (node (lf 10805813397) (lf 1008923975214694486) (lf 990899677141106756) (lf 10805813397)) (node (lf 98531217785703672605851654) (lf 1008911876090232872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 120959097602084) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 9002839851673342902292) (lf 3260743) (lf 3260743))) (node (node (lf 127005875298439) (lf 837748701165731856) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628101) (lf 981883680853753908) (lf 7315628101) (lf 7315628101)) (node (lf 16577896691) (lf 990899682979577924) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 1098976173398310948) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 927848735286345744) (lf 107759119400996) (lf 1335429)) (node (lf 58827831894059) (lf 8855364976076177129488) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510206993) (lf 7600959378354602573878) (lf 6510206993) (lf 6510206993)) (node (lf 16980549813) (lf 111057654505546) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537279627) (lf 107214866432040) (lf 945847188192903206) (lf 10537279627)) (node (lf 134702591025331) (lf 1135012667535654936) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 1135017065582329928) (lf 1777753) (lf 1777753)) (node (lf 1056879) (lf 7305658325498614562824) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 1098979471933669432) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 8855337961075482624028) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1135030266232520860) (lf 945830694914506760) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473695) (lf 990866692060708872) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 963849490866044944) (lf 990907373722501202) (lf 1269903)) (node (lf 7047028807) (lf 1080987063388209192) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 91266445205542) (lf 16577781959) (lf 16577781959)) (node (lf 3277145) (lf 891794097328144404) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 98966985670680) (lf 118754504278052) (lf 2483200005)) (node (lf 16174669969) (lf 85764591550488) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222141603906) (lf 8265006138411358617658) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896665) (lf 118760074477656) (lf 16577896665) (lf 16577896665))) (node (node (lf 13892706443) (lf 819750800632234030) (lf 828760194950823986) (lf 13892706443)) (node (lf 135802102669491) (lf 138546787287064) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272265) (lf 9298122896727891165262) (lf 15101272265) (lf 15101272265)) (node (lf 2023663) (lf 8117369107938839773192) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 109964249694280) (lf 990907372917112892) (lf 1269787)) (node (lf 11806492703664705601592) (lf 9298140883638609985564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942040) (lf 882810540257738772) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522863) (lf 1098959680723779604) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 810727101253877776) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 6863008549512073887796) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 1098983324385181746) (lf 16846250187) (lf 16846250187)) (node (lf 3342691) (lf 9002983966861419020308) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 89620666974236) (lf 1098969576328478758) (lf 13355786375)) (node (lf 133602945179827) (lf 5637472280) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 900825484228100160) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 666607514057605128) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 837768497676632116) (lf 891813885987225656) (lf 3422773267)) (node (lf 31339772715033) (lf 1134992876326158364) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 9298140915524447191126) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105569) (lf 909801896486076424) (lf 2105569) (lf 2105569))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 7969903274725300846660) (lf 1286173)) (node (lf 1613893) (lf 100061195714600) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 6375686180) (lf 1876131) (lf 1876131)) (node (lf 3473729) (lf 801722104512135188) (lf 3473729) (lf 3473729))) (node (node (lf 10773132748219717271556) (lf 7600869285471334072336) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 981897982089117834) (lf 7896071253637961613364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 120952655151164) (lf 16040714415) (lf 16040714415)) (node (lf 3195253) (lf 91266444738596) (lf 3195253) (lf 3195253)))) (node (node (node (lf 110510650499207) (lf 107212853379100) (lf 909818389160493094) (lf 110510650499207)) (node (lf 33538661834773) (lf 100061195714584) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400518164) (lf 8265105220901695832128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329235005) (lf 828737101985251336) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46732801187861) (lf 963877534855512118) (lf 7969885253729721565240) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 7896044218846057807900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 12818645087) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293461) (lf 891787499989942280) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084564) (lf 1008926174237950042) (lf 1098986069003436100) (lf 990879889489084564)) (node (lf 113812943986823) (lf 109956800512040) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258149) (lf 12818677796) (lf 7047258149) (lf 7047258149)) (node (lf 3244369) (lf 945837291111677972) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981061849222) (lf 7379562399781945344016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 8043744285419708792884) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 107764958199876) (lf 16577880275) (lf 16577880275)) (node (lf 123156241842243) (lf 990893079265738788) (lf 123156241842243) (lf 123156241842243))))) (node (node (node (node (lf 1335431) (lf 981874338628845584) (lf 108858631045156) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1008885487811330064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 598033) (lf 8855337975369133785142) (lf 598033) (lf 598033)) (node (lf 2023543) (lf 1098989367538212938) (lf 2023543) (lf 2023543))) (node (node (lf 1187973) (lf 10939433000) (lf 9002983976757023670310) (lf 1187973)) (node (lf 134152768102578) (lf 1008916274136809496) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287348809) (lf 9298122893429356281928) (lf 53332287348809) (lf 53332287348809)) (node (lf 974959) (lf 747672311913824264) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 900827140743299136) (lf 972885277557686332) (lf 14429905047)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 105012488110088) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 1098953083654602760) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 1134986279256260624) (lf 9003002018643323879512) (lf 1564823)) (node (lf 57729259986953) (lf 837765193840148526) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243881) (lf 105015708942378) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440987) (lf 8117477200926966628372) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 102265520603160) (lf 1098999263142838308) (lf 10000343173)) (node (lf 16174817425) (lf 864776894657298456) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 7896107285733515526202) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248985273) (lf 120953259155548) (lf 17248985273) (lf 17248985273))) (node (node (lf 7600842263877932630150) (lf 864786796906020910) (lf 97863514685490) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 1135024762163740696) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 9298167932724164952142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 828737102253850632) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 1008916278633300040) (lf 990910671452045372) (lf 6107389979)) (node (lf 12953526433) (lf 95663149137960) (lf 12953526433) (lf 12953526433)) (node (lf 1153045214564909216) (lf 945860935041040404) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359031) (lf 8117315071340380995604) (lf 3359031) (lf 3359031))) (node (node (lf 15100813469) (lf 927820693310341136) (lf 15100813469) (lf 15100813469)) (node (lf 972888033719779464) (lf 8264961099116549947444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788193594314408036) (lf 891813887665029176) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3228009) (lf 81371109064724) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 8117369124431514189862) (lf 13355901063)) (node (lf 133603213631667) (lf 138546786926616) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 8855337980866691924032) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 666607515668217864) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 963877534721294388) (lf 990893079265771576) (lf 12013707411)) (node (lf 35737953443865) (lf 7379508363183486566428) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 8855446081551400173658) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 74773770502152) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 119859854393428) (lf 8117513256112264724548) (lf 10478164982626875818004)) (node (lf 109964384813188) (lf 864793387331960872) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892515) (lf 107764957872164) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 7231952420594004721684) (lf 3178821) (lf 3178821))) (node (node (lf 10773348927598900822020) (lf 8855247882485865283600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 761931) (lf 7600959377255090946100) (lf 761931) (lf 761931)) (node (lf 13577380161132323242088) (lf 7248535612) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3252619) (lf 6979665956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 1008895937198424092) (lf 91266713354278) (lf 900799099506311300)) (node (lf 64324987412501) (lf 1135007169977434136) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 9298167925027583557696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 909801896485879816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339626131) (lf 1080963977066709046) (lf 7969939296925250109496) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 9297996768450533867548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057693) (lf 74773166325768) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 909801898499457032) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 1080987066810892384) (lf 1098987168515031110) (lf 221207)) (node (lf 118211393151111) (lf 113255335444520) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 105014500868134) (lf 7852564549) (lf 7852564549)) (node (lf 3277139) (lf 81371108704276) (lf 3277139) (lf 3277139))) (node (node (lf 57727112241189) (lf 8265006115321614434320) (lf 57727112241189) (lf 57727112241189)) (node (lf 999912930287337614) (lf 9298167918430513791028) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 1098986069003329604) (lf 16309182643) (lf 16309182643)) (node (lf 89619861667856) (lf 107756703416356) (lf 89619861667856) (lf 89619861667856)))))) (node (node (node (node (node (lf 155653) (lf 819744752043212816) (lf 7248248868) (lf 155653)) (node (lf 57728185999397) (lf 8043681215233716191248) (lf 57728185999397) (lf 57728185999397)) (node (lf 794703) (lf 7896044233139708969014) (lf 794703) (lf 794703)) (node (lf 13724936101522781667380) (lf 108858899685446) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5033517067) (lf 1135014318951071772) (lf 8117450189224807006246) (lf 5033517067)) (node (lf 64325255864357) (lf 1008908577555300376) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 8265069196502723313736) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946164) (lf 74774038741000) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 98966046916740) (lf 900822190994817082) (lf 972878681830260792) (lf 98966046916740)) (node (lf 33539064504349) (lf 8855301932278463594524) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218715) (lf 882810539452432392) (lf 139103322218715) (lf 139103322218715)) (node (lf 3391773) (lf 945830695786921992) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 702640708586242064) (lf 990902975675990090) (lf 778255)) (node (lf 8486466154191170060422) (lf 123151745450024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 882796792805621798) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 8117450179329202356244) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 1134996725959720976) (lf 1098989367538040868) (lf 1335443)) (node (lf 11745419407) (lf 8855401004873196158992) (lf 11745419407) (lf 11745419407)) (node (lf 6510157841) (lf 8855401025763917086774) (lf 6510157841) (lf 6510157841)) (node (lf 2023639) (lf 115455701016658) (lf 2023639) (lf 2023639))) (node (node (lf 3154255887) (lf 123156241842216) (lf 972878680487821354) (lf 3154255887)) (node (lf 30239992635415) (lf 981897974504865816) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 9298239987019668127816) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105583) (lf 74770817564680) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846089) (lf 981890282822516800) (lf 990900775847247932) (lf 48932092846089)) (node (lf 1581247) (lf 1008892084881096732) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 105013292859412) (lf 1827035) (lf 1827035)) (node (lf 3424553) (lf 882786895388770324) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 7379400270195359711248) (lf 134148204101736) (lf 2214830097)) (node (lf 48933166948361) (lf 927837186387722286) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 860288695843356722) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 8117513229723985657876) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 13086916632) (lf 91263491981350) (lf 1105927)) (node (lf 63225878470707) (lf 1080949679992307736) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089988771729391762) (lf 1008908577555513402) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153056760913395896) (lf 1098999263142862940) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10805715081) (lf 1008901984982138926) (lf 9002956961756329164850) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 810733698323644444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 1008926169741606996) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969217) (lf 7969822176946659196936) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 113262784577614) (lf 1098999263142838332) (lf 14698127515)) (node (lf 581699) (lf 98961684070440) (lf 581699) (lf 581699)) (node (lf 942183) (lf 81370840555540) (lf 942183) (lf 942183)) (node (lf 3244349) (lf 882786895388819476) (lf 3244349) (lf 3244349))) (node (node (lf 1335331) (lf 1134986279256391696) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 7896044232040197341236) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 105015709368376) (lf 16175194343) (lf 16175194343)) (node (lf 3195245) (lf 828753594659684388) (lf 3195245) (lf 3195245)))) (node (node (node (lf 22541666230281) (lf 864780749122306076) (lf 7231952430489609371686) (lf 22541666230281)) (node (lf 8929061901273685835922) (lf 98961684070424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 8265069192104676802624) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846119099) (lf 8117233999950018412552) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 1080971125033140276) (lf 7453367412465659838520) (lf 14161240211)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 6241869909) (lf 12818571306) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 7748515291257270468616) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 138551552344148) (lf 972885278631592004) (lf 10537361557)) (node (lf 47834058006599) (lf 900825483422728232) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 115461539381284) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 8117396136133673811988) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 8855256889685120040976) (lf 100617059360903) (lf 100617059360903)) (node (lf 761925) (lf 927840484922605620) (lf 761925) (lf 761925)) (node (lf 7986896947) (lf 945863686705791044) (lf 7986896947) (lf 7986896947)) (node (lf 3416479) (lf 990889780730806308) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 878307490117713936) (lf 945863679390810148) (lf 1106053)) (node (lf 10920940896786378440740) (lf 927820693713305616) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7583948873) (lf 8265006136212335362102) (lf 7583948873) (lf 7583948873)) (node (lf 16980549875) (lf 990902975072010314) (lf 16980549875) (lf 16980549875))) (node (node (lf 1663115) (lf 107214463729704) (lf 7748542329347709157414) (lf 1663115)) (node (lf 64325524299797) (lf 963875879145439256) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571222) (lf 981894675970031688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754468896988) (lf 6789149491433807593480) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3691192343) (lf 963872585778118714) (lf 9003002001051137835064) (lf 3691192343)) (node (lf 68723839311925) (lf 7896107269240841109532) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553499295962) (lf 909832137216704520) (lf 138553499295962) (lf 138553499295962)) (node (lf 3522845) (lf 972852293551194120) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 900799095143333904) (lf 8117540285406610391122) (lf 1319055)) (node (lf 57729259987013) (lf 1080981565829988392) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 972868785353195558) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539287) (lf 7453376399873705295892) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 13086556184) (lf 1098993765584617508) (lf 1409359877)) (node (lf 1581231) (lf 8855446040869469945872) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1098993765584724050) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 138549404860456) (lf 990910671452045354) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 117653516222488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509769) (lf 1080977167783460942) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056431) (lf 801715504489578504) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252196339615170568) (lf 1080971125838446656) (lf 111057922768956) (lf 84628054252196339615170568)) (node (lf 1581121) (lf 8265105201110486532124) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 860285395295158292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260715) (lf 990873288056274964) (lf 3260715) (lf 3260715))) (node (node (lf 4362346521) (lf 8264843985735028801552) (lf 4362346521) (lf 4362346521)) (node (lf 7047028745) (lf 8265123225404600696878) (lf 7047028745) (lf 7047028745)) (node (lf 7315742763) (lf 105015306682418) (lf 7315742763) (lf 7315742763)) (node (lf 3539297) (lf 8117540251321749930004) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 123158389325848) (lf 990883183660974118) (lf 9597689991)) (node (lf 92487031319405306755432466) (lf 102258474024984) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610195) (lf 9298167921729048674362) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 134148204068959) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 1098976173398753330) (lf 1204243)) (node (lf 31339772813337) (lf 85767544438812) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 1135039055815114836) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050849) (lf 9002839845076273135624) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 7969885260326791331908) (lf 14698111115)) (node (lf 1630403) (lf 1135006070465789992) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 7453286327881157722132) (lf 3375425) (lf 3375425))) (node (node (lf 417827) (lf 6715425569931664982032) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 7379562419573154644020) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 107758515421244) (lf 16040943791) (lf 16040943791)) (node (lf 3482023) (lf 945847186716147748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 927831143905607708) (lf 828753598149492774) (lf 79790579942186610048679940)) (node (lf 31339638579221) (lf 837769590141796376) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 1080969471202066496) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889492541) (lf 747672307484622856) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29139004497941) (lf 864791194952532022) (lf 882806689014251576) (lf 29139004497941)) (node (lf 33539064487963) (lf 7084387479601361141788) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869853) (lf 107764958093380) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 882780301003620360) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 9003002007648207601732) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 1080969471201902632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 120952655151140) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 882786895388966932) (lf 3293511) (lf 3293511))) (node (node (lf 819750800901554310) (lf 8043618164838932889616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1008905279020630068) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 990899676537126980) (lf 16846332147) (lf 16846332147)) (node (lf 3383707) (lf 101159096746020) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 89619862028304) (lf 107759387836452) (lf 1597573)) (node (lf 10994520702000933650442) (lf 9298086833846011674640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583948817) (lf 900819986669961270) (lf 7583948817) (lf 7583948817)) (node (lf 16443547829) (lf 111057922941002) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187979) (lf 105564055535656) (lf 9002956955159259398182) (lf 1187979)) (node (lf 134702322573461) (lf 927851479636181016) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 8043744296414825070664) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056863) (lf 7453232278088559411208) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 891820483057057852) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 9298059818845317169180) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138553297944732) (lf 972852292678778888) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490079) (lf 9003001974662858768392) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 981863889643962384) (lf 9003002015344788996178) (lf 1564827)) (node (lf 4899528713) (lf 1135030259721961512) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 105014501408806) (lf 16577781927) (lf 16577781927)) (node (lf 3342681) (lf 9002902902068126203924) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630683653) (lf 107214463729688) (lf 1098997064119549988) (lf 4630683653)) (node (lf 1581201) (lf 810733698323546136) (lf 1581201) (lf 1581201)) (node (lf 102157552558725185994768402) (lf 8855301948771138011194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896633) (lf 118754504335448) (lf 16577896633) (lf 16577896633))) (node (node (lf 11745222791) (lf 878301994572759086) (lf 9002839868166017318962) (lf 11745222791)) (node (lf 101717107859607) (lf 981902372551442456) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 8265123242996786741326) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023615) (lf 801715507442368520) (lf 2023615) (lf 2023615))) (node (node (lf 1946378251) (lf 963880284506996808) (lf 115455700910140) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 8855446047466539712540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714764448) (lf 882786897200971796) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162419) (lf 7231871355800711905300) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 837748699420753936) (lf 6510092321) (lf 6510092321)) (node (lf 119310502125705) (lf 7084369478396991160372) (lf 119310502125705) (lf 119310502125705)) (node (lf 137454927306954) (lf 105015708975160) (lf 137454927306954) (lf 137454927306954)) (node (lf 3539303) (lf 990873288862040084) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11208351879) (lf 107212853018652) (lf 801731997163995174) (lf 11208351879)) (node (lf 102816485367955) (lf 117653515862040) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995624981) (lf 7896107289032050409536) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 6124985639985762959368) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 864790095440904244) (lf 909828284765143096) (lf 5570453523)) (node (lf 35737953542185) (lf 6715425576528734748700) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 8855446079352376918102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105537) (lf 945830694041911304) (lf 2105537) (lf 2105537))) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 8117477227315245695044) (lf 33537051025429)) (node (lf 5704851525) (lf 1008906378532012072) (lf 5704851525) (lf 5704851525)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 801722104780570644) (lf 3506497) (lf 3506497))) (node (node (lf 10773348927599102173218) (lf 810727103401459728) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1053955576127045770) (lf 8265006135112823734324) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 12818645052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277173) (lf 91266713174052) (lf 3277173) (lf 3277173)))) (node (node (node (lf 110510650499205) (lf 963877533110681628) (lf 972868784883204134) (lf 110510650499205)) (node (lf 64325524299827) (lf 981884780365135896) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 8855401031261475225664) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 74770817515528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83417800140907063963435012) (lf 981884785264377910) (lf 891813888269008952) (lf 83417800140907063963435012)) (node (lf 138001260109979) (lf 8043618171436002656284) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 12818677855) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326229) (lf 9002902895471056437256) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 1008926176385433690) (lf 8117477228414757322822) (lf 270363)) (node (lf 127008023060679) (lf 1008916274136809512) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 7248535588) (lf 7852630117) (lf 7852630117)) (node (lf 3342673) (lf 972858889278554132) (lf 3342673) (lf 3342673))) (node (node (lf 8486322024707295297670) (lf 7600923328666862616592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 8265105214304626065460) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 107759388057668) (lf 16577880243) (lf 16577880243)) (node (lf 107212047581200) (lf 101162049536036) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1597575) (lf 1008895936393117712) (lf 972888576092618788) (lf 1597575)) (node (lf 1433647) (lf 1080943082922999824) (lf 1433647) (lf 1433647)) (node (lf 925793) (lf 8265069186607118663734) (lf 925793) (lf 925793)) (node (lf 7986798647) (lf 972892974609006674) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286289) (lf 13086916648) (lf 990883184466690086) (lf 1286289)) (node (lf 134152566751380) (lf 1080973869248479256) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348761) (lf 8265123239698251857992) (lf 53332287348761) (lf 53332287348761)) (node (lf 909407) (lf 747672312182259720) (lf 909407) (lf 909407))) (node (node (lf 963870385950048390) (lf 927847087293972544) (lf 990899676335603772) (lf 963870385950048390)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 778331) (lf 74773770788872) (lf 778331) (lf 778331)) (node (lf 3227941) (lf 747678904554389524) (lf 3227941) (lf 3227941))) (node (node (lf 1564815) (lf 702640709391581200) (lf 1098997064119681112) (lf 1564815)) (node (lf 5973286981) (lf 864786791604420654) (lf 5973286981) (lf 5973286981)) (node (lf 62129453998121) (lf 107764957872170) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490139) (lf 909808495569223700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 107214866432024) (lf 7248609316) (lf 13221568645)) (node (lf 131954281660560) (lf 900805692213133336) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 8265042167208377647162) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443449529) (lf 120959097733212) (lf 16443449529) (lf 16443449529))) (node (node (lf 1187857) (lf 900815593925050414) (lf 1098976173398392882) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1008926169741606936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 981902372551442516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 7231952413996934955016) (lf 8658067569) (lf 8658067569))) (node (node (lf 85232590957988797898440714) (lf 1008916280780783688) (lf 118754235842620) (lf 85232590957988797898440714)) (node (lf 17248559289) (lf 819754091852234792) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 945837291984273428) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 747678908983590932) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 79170474672144) (lf 12953329809) (lf 12953329809)) (node (lf 110514207752328) (lf 9297978767246163886132) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584210991) (lf 972882535221231672) (lf 7584210991) (lf 7584210991)) (node (lf 3260777) (lf 1098959680724336660) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13356032135) (lf 878300893853155356) (lf 801732000116785190) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 95663149137944) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076869) (lf 9298059838636526469184) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315739) (lf 7231790284410349322248) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 981891933230809140) (lf 101162049568824) (lf 14161191059)) (node (lf 11511056563710483300376) (lf 810733700471226396) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 53332555817045) (lf 9298167939321234718810) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 74774038937608) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 123156241842260) (lf 945863680867319876) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 102260219002920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 107758515421220) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 7305739396888977145876) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 893003) (lf 900818887158333492) (lf 893003) (lf 893003)) (node (lf 17181843694) (lf 891820491177246788) (lf 17181843694) (lf 17181843694)) (node (lf 3449251) (lf 828760191729549348) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960357789828) (lf 1008913529384468508) (lf 1098969576328626214) (lf 109960357789828)) (node (lf 33538930286629) (lf 864793387331960856) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 9298239982621621616704) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 945830694041714696) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626117) (lf 1080971125167358006) (lf 8117513249515194957880) (lf 99516339626117)) (node (lf 137451705688218) (lf 7379562406379015110684) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369941) (lf 105012487602184) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 909801898767892488) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 1080987068958376032) (lf 8117513259410799607882) (lf 221199)) (node (lf 127008023044231) (lf 1008919572671741992) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 860285396503117862) (lf 7852564517) (lf 7852564517)) (node (lf 3293523) (lf 1098959680723976212) (lf 3293523) (lf 3293523))) (node (node (lf 31338833174537) (lf 8855301925681393827856) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 9298239976024551850036) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 909835982755938374) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107212047712272) (lf 111055640952868) (lf 107212047712272) (lf 107212047712272)))))) (node (node (node (node (node (lf 286725) (lf 878301992559493136) (lf 134148203708452) (lf 286725)) (node (lf 57727112224777) (lf 8265042144118633463824) (lf 57727112224777) (lf 57727112224777)) (node (lf 925775) (lf 8264979114614571089974) (lf 925775) (lf 925775)) (node (lf 13724904574675183108148) (lf 1098987168514957382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9814001136677396004875) (lf 95668450738216) (lf 882796793409601574) (lf 9814001136677396004875)) (node (lf 64325255864341) (lf 1135009369000722456) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 8855365006862502707272) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975708) (lf 1098953083654012936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733704834072708) (lf 900827140340645946) (lf 9002983986652628320312) (lf 810733704834072708)) (node (lf 68723570860085) (lf 9298023790048298139676) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890977949) (lf 882780300131205128) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440925) (lf 9002956938666584981512) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 810727101253746704) (lf 990902975944425546) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 131948912214056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 909832139229970470) (lf 7047274567) (lf 7047274567)) (node (lf 3359063) (lf 882786897804951572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 89620666875928) (lf 972892974139195428) (lf 1597587)) (node (lf 16040452263) (lf 9298122862643030704144) (lf 16040452263) (lf 16040452263)) (node (lf 7583899665) (lf 8265123229802647207990) (lf 7583899665) (lf 7583899665)) (node (lf 2023607) (lf 115461539594322) (lf 2023607) (lf 2023607))) (node (node (lf 5301739535) (lf 123158389325864) (lf 6979813418) (lf 5301739535)) (node (lf 65424633258023) (lf 1008919572671741976) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 963883575726997582) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105567) (lf 882780298319052808) (lf 2105567) (lf 2105567))) (node (node (lf 84626873552489231146975240) (lf 1008911880586788928) (lf 108858631045180) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 1080949679992766492) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 81370236092436) (lf 1827031) (lf 1827031)) (node (lf 3457321) (lf 909808493555646484) (lf 3457321) (lf 3457321))) (node (node (lf 4362346525) (lf 7600761199080276983824) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 963865983540953134) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960348811304) (lf 882810542271004722) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440993) (lf 945837292588253204) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 117658683621400) (lf 882796790993469478) (lf 2617319431)) (node (lf 92484965266054652776169490) (lf 1134992876326060056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 1080966172667183162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 135256306548920) (lf 12818677864) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1187977) (lf 1008913530592428078) (lf 8117540267814424346674) (lf 1187977)) (node (lf 1515577) (lf 837755296490520604) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 1080983764853276756) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657838145) (lf 8117396129536604045320) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 7248609340) (lf 12550627475)) (node (lf 614467) (lf 981883680853491752) (lf 614467) (lf 614467)) (node (lf 942187) (lf 105013293449236) (lf 942187) (lf 942187)) (node (lf 3277117) (lf 909808493555695636) (lf 3277117) (lf 3277117))) (node (node (lf 303139) (lf 783705505637187600) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 8264979113515059462196) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 101162318291000) (lf 16175194319) (lf 16175194319)) (node (lf 3244397) (lf 91263491948580) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133852274697) (lf 878307490923020316) (lf 7969822193439333613606) (lf 40133852274697)) (node (lf 1482805) (lf 963869282075574296) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 8855365002464456196160) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298289549712696230074) (lf 666607518621007880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 1135014320561684532) (lf 7748515317645549535288) (lf 14161436819)) (node (lf 105565532897460) (lf 6863008536317934354460) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725718605909) (lf 105015306608690) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293449) (lf 7969876220142187741192) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 981902377450422358) (lf 972885278900027460) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 927847081589604392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1597603) (lf 115455096930340) (lf 1597603) (lf 1597603)) (node (lf 3211591) (lf 828743702276407316) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 7084387473004291375120) (lf 127005875364007) (lf 127005875364007)) (node (lf 892997) (lf 8265069185507607035956) (lf 892997) (lf 892997)) (node (lf 8255332403) (lf 945863680263340100) (lf 8255332403) (lf 8255332403)) (node (lf 3441021) (lf 97863514603556) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 900827137522073616) (lf 972885277557686308) (lf 1138821)) (node (lf 10920940896786378440712) (lf 8043708236831480463376) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5302198289) (lf 8855301946572114755638) (lf 5302198289) (lf 5302198289)) (node (lf 16443662517) (lf 1004423676739420234) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624270987) (lf 107214597963816) (lf 909818391173873702) (lf 13624270987)) (node (lf 64324987297813) (lf 1008911876090232856) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 1008916274136907848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056891) (lf 747672308961034248) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 981886984287633466) (lf 101162318364728) (lf 5838675991)) (node (lf 68723839311901) (lf 8043681221830785957916) (lf 68723839311901) (lf 68723839311901)) (node (lf 123160135155868) (lf 909801897895477256) (lf 123160135155868) (lf 123160135155868)) (node (lf 3359007) (lf 9002983960264349253640) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 927820693310210064) (lf 972892975481421906) (lf 1564833)) (node (lf 40136939708425) (lf 1008926169741606952) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 990896932522786854) (lf 16040911047) (lf 16040911047)) (node (lf 3178841) (lf 7748524305053594992660) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 95668450738200) (lf 990910671452045348) (lf 2483101701)) (node (lf 1433745) (lf 9298167898639304491024) (lf 1433745) (lf 1433745)) (node (lf 50033618231379) (lf 864793388674187322) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 990910671653404760) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 138551552344104) (lf 828760191998033970) (lf 13892722831)) (node (lf 101717107957927) (lf 123151745450008) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 8043744299713359953998) (lf 15101272279) (lf 15101272279)) (node (lf 2056415) (lf 7231925392399170682888) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252200188107210760) (lf 1135012670153392192) (lf 1098989367538040892) (lf 84628054252200188107210760)) (node (lf 35738222010401) (lf 8855401011470265925660) (lf 35738222010401) (lf 35738222010401)) (node (lf 141302345474265) (lf 860288693830090772) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359023) (lf 81370840072212) (lf 3359023) (lf 3359023))) (node (node (lf 6509830169) (lf 8855139796094808195088) (lf 6509830169) (lf 6509830169)) (node (lf 57730333745161) (lf 8855446057362144362542) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 105015306715186) (lf 7181262891) (lf 7181262891)) (node (lf 3162467) (lf 972858890352525332) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 131954482479128) (lf 91266444771366) (lf 10134560903)) (node (lf 102816619602099) (lf 105557411561496) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 9298239979323086733370) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615707) (lf 134153237332076) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 819754099167117364) (lf 1098976173398786098) (lf 3422724115)) (node (lf 35737953558569) (lf 1008892084880736284) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050817) (lf 882780298319200264) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 891820485338775620) (lf 14698373275)) (node (lf 1663171) (lf 864791188308672552) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 105014500835364) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 7748434233061047418900) (lf 3408193) (lf 3408193))) (node (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 7600923348458071916596) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 111057050353724) (lf 16040911055) (lf 16040911055)) (node (lf 3539313) (lf 972868784883023908) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760605864921497911300) (lf 927848736091652124) (lf 9002839861568947552294) (lf 79791760605864921497911300)) (node (lf 64325255864371) (lf 864791188308672536) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1135012667535818816) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 74769609555976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 900827140072210486) (lf 882806689282687032) (lf 46731190542357)) (node (lf 33539064422427) (lf 7379535384781250838556) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605853) (lf 115461539487826) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 9002893888271801679880) (lf 3490065) (lf 3490065))) (node (node (lf 14832378013) (lf 1080981571400237142) (lf 107759388131396) (lf 14832378013)) (node (lf 118211393167559) (lf 1135012667535654952) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 12818645028) (lf 7852597349) (lf 7852597349)) (node (lf 3342663) (lf 891794094777925652) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981531652258) (lf 8264979093723850162192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302214727) (lf 1080962874132299828) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 107764958167108) (lf 16443662547) (lf 16443662547)) (node (lf 3506559) (lf 882806686598234148) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 107212048072720) (lf 1098986069003108388) (lf 1138823)) (node (lf 10994736881380318601250) (lf 963849490866536464) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 794697) (lf 7896107283534492270646) (lf 794697) (lf 794697)) (node (lf 139104664461493) (lf 122609103372362) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286283) (lf 109964249595944) (lf 972868785957175334) (lf 1286283)) (node (lf 134702591025301) (lf 109956800512024) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 8265105225299742343240) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007735) (lf 7969741112153366380552) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 909834881834975292) (lf 12282159239)) (node (lf 11658900734477227950108) (lf 927827290783072284) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 138553499295900) (lf 990896930509520904) (lf 138553499295900) (lf 138553499295900)) (node (lf 3522847) (lf 74774039298056) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 1008885487810838544) (lf 1098993765584797778) (lf 1826971)) (node (lf 57730333745223) (lf 1135039055815114792) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 91266713640998) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 7748542319452104507412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 100066497314840) (lf 120953259130916) (lf 4630814725)) (node (lf 1974465) (lf 819740897712504856) (lf 1974465) (lf 1974465)) (node (lf 102158438002440724053245970) (lf 9298023806540972556346) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577667257) (lf 1098997064119607384) (lf 16577667257) (lf 16577667257))) (node (node (lf 13892706439) (lf 837765199141748782) (lf 972875381952970802) (lf 13892706439)) (node (lf 135802102669479) (lf 1008923970718318616) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 801715507710803976) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 981894680869027912) (lf 115455969345596) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 9298167905236374257692) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397716005191840) (lf 909832138022010900) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227955) (lf 7748380189865518874644) (lf 3227955) (lf 3227955))) (node (node (lf 10805813393) (lf 864770297587630096) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 7379517383576880857140) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194667) (lf 882810542673657912) (lf 7584194667) (lf 7584194667)) (node (lf 3178857) (lf 990873289130475540) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 783715955829489692) (lf 7231925408891845099558) (lf 13355835527)) (node (lf 133603213615283) (lf 123151745089560) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 8043681241621995257920) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 6567707497755597504520) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 900818892459933748) (lf 945857082320977976) (lf 10134659219)) (node (lf 35737953542169) (lf 6862999529118679597084) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 9298167937122211463254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 972852292208787464) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537319477269) (lf 117660831105108) (lf 909834883848290372) (lf 33537319477269)) (node (lf 97926681115941660810297348) (lf 1080963973643681832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 12818284580) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 9002812830075578630164) (lf 3522881) (lf 3522881))) (node (node (lf 10773348921001831055364) (lf 7896017190651223769104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 8855301945472603127860) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 6980100156) (lf 1974385) (lf 1974385)) (node (lf 3309941) (lf 1098969576328445988) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79174032212100) (lf 981874339434151964) (lf 990883183661121574) (lf 79174032212100)) (node (lf 29140480991253) (lf 1008906378532012056) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 9298122889031309770816) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 882780298319003656) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840614172431630340) (lf 1008906383028650038) (lf 7969903268128231079992) (lf 83418980840614172431630340)) (node (lf 104466155454618) (lf 8264979100320919928860) (lf 104466155454618) (lf 104466155454618)) (node (lf 8389402717) (lf 860268901815189512) (lf 8389402717) (lf 8389402717)) (node (lf 3375385) (lf 7969903241739952013320) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 1080983770423492698) (lf 972886378143219782) (lf 270359)) (node (lf 118210990497927) (lf 1080973869248479272) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 134153237332004) (lf 7315693637) (lf 7315693637)) (node (lf 3162451) (lf 990873288056471572) (lf 3162451) (lf 3162451))) (node (node (lf 31338833174565) (lf 864770298930003984) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 8265123228703135580212) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 122608700719172) (lf 16846315731) (lf 16846315731)) (node (lf 734172510832263184) (lf 101162317971492) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1204363) (lf 1008913528579162128) (lf 990902974870536228) (lf 1204363)) (node (lf 25841409253391) (lf 1134986279256752144) (lf 25841409253391) (lf 25841409253391)) (node (lf 794641) (lf 1080963973643927606) (lf 794641) (lf 794641)) (node (lf 7986667575) (lf 990907379560972370) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286277) (lf 117660831105064) (lf 9003001991155533185062) (lf 1286277)) (node (lf 134152768102548) (lf 1135017065582231576) (lf 134152768102548) (lf 134152768102548)) (node (lf 48934106505241) (lf 8855419050058031251528) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457138689183988937637950) (lf 9002758780282980319240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 927848738507571264) (lf 107759119401020) (lf 31337759285257)) (node (lf 516155) (lf 8855364982673246896156) (lf 516155) (lf 516155)) (node (lf 778327) (lf 105012488142856) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 801722100888141844) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627507527822) (lf 6641530507245635469328) (lf 1098997064119713880) (lf 8191210140627507527822)) (node (lf 7047028805) (lf 900815588623450158) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040712) (lf 111057050353706) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539291) (lf 909808495837659156) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1220741) (lf 105564055535640) (lf 134148204068900) (lf 1220741)) (node (lf 1466419) (lf 85767544340504) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 8855337977568157040698) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248755897) (lf 120953527591004) (lf 17248755897) (lf 17248755897))) (node (node (lf 1224996691971784712) (lf 900827139535339566) (lf 882803390479368242) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 1080987063388209176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 1008923970718318676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067553) (lf 7305739390291907379208) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 1080973874818842696) (lf 1098997064119550012) (lf 10537361555)) (node (lf 1153027620231119008) (lf 837768490630152232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 972858889748545556) (lf 876645) (lf 876645)) (node (lf 3506487) (lf 747678909252026388) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 981863889644093456) (lf 15100813457) (lf 15100813457)) (node (lf 972888033719779464) (lf 7084387492795500675124) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449927727) (lf 1004421476508172344) (lf 7449927727) (lf 7449927727)) (node (lf 3309929) (lf 1098959680724369428) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7305658333200028598407) (lf 819744752848519196) (lf 801732000385220646) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 819754091852234776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672078421) (lf 927847081992372288) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315707) (lf 7453151213295266594824) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 1008905283517022260) (lf 101162318004280) (lf 12013723795)) (node (lf 106115288719541) (lf 7896017197248293535772) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321755) (lf 9298240000213807661152) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 1098953083654209544) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020239958042) (lf 123158389325908) (lf 945863681135755332) (lf 10478164998020239958042)) (node (lf 1026930679425286276) (lf 1008908577555300392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 108864469516324) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 7453313349478921994260) (lf 3260741) (lf 3260741))) (node (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738821) (lf 8265042163909842763828) (lf 6241738821) (lf 6241738821)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771)) (node (lf 3187075) (lf 97860561813540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109960827576454) (lf 1080953531236483100) (lf 7453367402570055188518) (lf 109960827576454)) (node (lf 33538930286613) (lf 900822184887795736) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 927851480038883400) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 972852292208590856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 1135007172595253302) (lf 9002956965054864048184) (lf 810733704834072708)) (node (lf 35738222026805) (lf 864776895999770652) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241820701) (lf 860288693024784392) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 7969939270536971042824) (lf 3522841) (lf 3522841))) (node (node (lf 778267) (lf 1135030262339436640) (lf 945866979402203210) (lf 778267)) (node (lf 8486466157489772093634) (lf 1080977167783411752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6778560549) (lf 860288695038050342) (lf 6778560549) (lf 6778560549)) (node (lf 3342675) (lf 7453367392674450538516) (lf 3342675) (lf 3342675))) (node (node (lf 57728185999399) (lf 9298023783451228373008) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998018190) (lf 7084387493895012302902) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 972886377539240006) (lf 2007157) (lf 2007157)) (node (lf 783715955024183312) (lf 118753161871396) (lf 783715955024183312) (lf 783715955024183312)))))))
set_option maxRecDepth 524288 in
private def p28941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ea932c65b05f1490e921900d1e4a1154808435f807a0d7a931c5c50b8615a2930c51b035213d4296525f9f1645a42279160a4bb3ee48b6845923291bd61a1803501ee1bd41ab44458bf6111292dc6cb0d094966293862d06ea123a84acf41212a116484551239efa44e422c9122888b039c22252578a361b1c29690d9066d49562ac801d03e50bee19382faa4a703742235251802a007403b524f80760404926c01900ed492e2ca85910d75092e0e6824aa493113c22c8ee6a48f0d4406e8444a48b196c17d4f09a48a3c042278f08a48b118422a8efea487490c79484511e59490e235845920511dee365877a867f1b3c19f524186a211123dfc7bf0dcf1e84373523f9132210c16d891ea47b00ec03e523b814a088a17ec32705f948e6193865b05f948de2b885a4a46b17442e685688a771b5c29d514da46a45941cd914ca46b0e9c1c79176a4671aac3508648a463072c042821a8ec31e843b0410981a200cc147845b23e2042407b46f38f421bca37ac7630e961bd278acf1508da11547834f159e02116c78a46678aaa155c33351c58b2e4712917c0f302b948b635886ad0d56079c1628199045507a635886ad03d208aa1fec523015e0ff2915c3250db2070419f52298db214e2913c6cf0d11489636083348d1b027404b868d00aa00a2902c575005e4812911d20d0d921aea3aec6d90eb94886090846701ed487e04282188e6b1f7c39a475d8a46070429d42ab86420aaa23ac4750eb936f618e8dbca43b0d3402b80b9070d486e15791c4a433125424e8ab2a42f02341e95215828a05041e952138a4e472c014813f033d48463a6872f8fda1cba907c7a50e0b1f94382520d8cae19542b441f1839e07c2905c08d07a947160e791c4a4130c9419f52078cb2142434451ff8b7a077c11151e18a5202e48f05107811a0f5a882c5090d1543663aa87a98f561ea2852c321059e36f26dfc6d50caa18343424dbd836a0ce23dcc65302760bca3bdc5c30d751ca629283270cca1aea1aec04306b91bc62fd80e704c11b962b981d88dc7162c025836c8dc307e436fd1b90dbb01bc325c71b08eb1f8437240cb8196440a21bc3e72209032e0658ec508ea10da323c7b70b4916ae32586a30c8d11d60178ff0886f032c762856b1fe2441410391b90bb2032c76283ad068f15ac38d86df0f7216a20edc7870fda1bda0ebc2072371032e88283dd0196023487b40cb8ef6441c2b585530aa2153486c8ff1038e11d421b90e9007a441401480cb1ec600cc37881db20ce16240eb87190e3e1b7437087af0dc60d1c2d5854883b71dec88390d90aa615447f88475086e43a401e80290de2032c7b18033220a071c2b5854d0a9607c4852821d0b5a076c38c871f0dba1b843948219010a1b8e37190f68de317842f190fb01ce42c2371c6f107ad032e8528ff1038e1dec88390d90aa6154423a843721d200f401480db2162178c066856b220a032c0ea87190dba1cd412582a101ba43ec3d783490a9616b42a4858903e6419a0eac1c703a9032e7f890d90aa6152c6de8dbf03f6419c0f88225019511d62a98551051e09e47b190b10076036c01444378072481c39086e30ec23fc401b834321b21dec883856b0aa6154401484371ec611bc1cf8356886f033439086e30ec21c6436e877706861dec883856b01b6037485890fb0bc6115c21b835708ea47fa903cff1006e071c2b581daa40b071c14581daa3ff15442a58389071a0e1487950d9a1b2014483381c90ef6441c2b58ff103f60a2c88291ff03a91f1e3ed87c683af07242b58ff103f6075a8ffc05321e6014483381fb0ad60e4c8ff5203851648063388608a3ff1c6c36f87b900a643cc2c391018bb2168a3bdc77b2209032e2a98551007600a48f280cb00ed1dee2c083e721d11bc6378846d08b6440426090fa8de31dec3ea86f10c1219bc88051fd8c62046c16051fb838e076a8fcc017001e01ea8fbc171020147d62b1854f06c147ce22d80d101f147c62be828f03b547be318811b091947b60d481870a5a1c3c3f687a28de312dc26090fb06921784068843882131c7c3e586f08207196426a408182120044081407f8102003403f51eb8a4614ea8f4d1e501fd479e33182f8a3cb036406b819ea3c71cd43ef87d0a3c3174c1fe51af8a52174c200435b86960d6a346c16502d6025c0cf80d7235d1a2e34586a10d1946be0e780a1005205940b591aea383074414a91c0a3bf14a41fe476d8f421db28eec34b06c11d9636e8764a3b7036c08251cf8696473a8ecc7df0e51001e00380030b5a08628ebc6e10ef547562c3836aa3a71b7c3dc47398dc21ce23b3c6df0ecd47461a5835ea39f16041b0473781b6041a395c7370fb61caa8e6c5890b491bb63e686eca397045408c8028a393045c0898028a38f19640a284d4a38b01740f94337863a0cda8e1c29101b609828e0c0db0be209828dfc141028a0f5a8dec6a90d4e059c0b6819ea373071c0eb50b5839e155c12d81f484df42d48dc826f200e09ac85e51bb8d521a8417e50b5a16a0a04134827d1fd509be13782851fbd46e68dc90b5a16a09d41458fdca16b3fe413890b4a3733fb4857827921c146de650841f141146d620b841b080628428d9c419083a101c64251b180aa46be02c819ea35b01041b051ab807e041a8d4c44b08ba3e928d3c1b50669) (ReplayFast.packedGroup 6 0x4c9e06d825ca64b046c247532386a20d3c26942ab8c3e0aaa990c60101e63ee2933d26702b14c7e37d86e8a63b4acc33d531b827212ea98cc19309ad4c5e8e98548a62b128c93b531383764b3a96ec32725b94c4601d930fa3aa01da986c03d06b54c2e37d875106714c261b983faa60f3b74982d07b03f24012981d1c507814c068f28104a5ff0dcc1ff52fd86de0ee297dc4ad08814be6077815aa5ef1e643d252f5866e4bce0af92f18e161d52977c5d704794bb63b18356a4771b3491d52eb8132484a0a0c13f028200a2974c10d025d4b9e2f79246a5cb067c15c822aa5c7050c91c52e18d461aac34452df8c521aea96ec65f05f617d62fa86baa5b7169496cd1d30e354b5e02980788cc7198c17e52d58cb2141434452d3826e0c040af52a7861e4a9a968c6ad05f94b3e36b8538a59b16048e852cb8d824b2619b867d258f1ebc3a752c580820d6a3b1c7230ec54b0e19a9229025d4b068e482c2a57f199426c52bd8136025401452bb8c3e4ae6088847aa56f00fc05052b58f2e1c0a959c70d0fd14ac609d84bca55f0dc42b452ad80a207c2955c5c90bb94aa6087812ea54f1b0419b52a5828a135a951c59707094a8609c84ef253f193c25e529d81de057294dc36f07fe4a66359848ea52f069c94ac6c5066d4a4e2838538a5231bbc3aa523b8a1648ea947c6c7066d1f3e3ab87cea51b06fc29c52678e0a1be292fc2db066148ee0dd8538a4531bf43aa52258272193c910c42f0975487e11a807ea407170411151f1a3ae1d7a8f6c1bb23d54756026804f033d469e0c3869ea14b171c1ff50958af642523f7c5c70bb91fb61b7848e8fd7039c2fd82628fcb003400c81068fc71bec097468d807e1a323f0c57b0c8d1f7e28d91ec8dc300bc37047dda4e6497a3edc02d24411f562be92028f9b1474933477b8cae1dea1b0c34f06c11f2e191923a85f30cac17c47b58a4648a23d9c31d244904260e381088f6316bc90f47ab868a47523d0c03323e11b960e386e48f3b1b1c8524247839a091a0e9c1c703a50ce618e8338842f072c10b421b8396086a10cc1cb04310d9e1a2836686db0d141b642ad86420ab2111c32304450aa619082a883b3071c0ec421583960852126c1cd049909260e682488eb30c748d34335863a0cd2199c31d06650cc618e833086d30d141b4436b868a0daa219c349086510ee1a4843a886b0d2421a44bd8a3a12f2380c7590e011d5e3ac87568e671d6439946ff8eb21bfa0c3c7ab030d1c2e3d5870a8e971eac3ce46ef8f561bba37ec7ab0df91d263a587488e471d2c391477d8f421df2043c7cd010d1c9e3e687268f071f743c1478b8fba1e2a3d7c7e50fc51e663f287988f031f943c047158fda1c5236dc7ed0db51e5e3f687968f0f1fb43c347438fda1d0a39dc7ed0e7504f63e5813c8f271f2c3ea47918f961e4a3a3c7cb0e8d1dce3ed87728e8b1f6c3a247778fc21e423b8c7e10ee11d063f087408e271f7c389400b8fbe002a38bc7df0eed1a7e3f7869e8e2b1fac34f458d8f6a16322a4c7b10a911c4e3d785488e231ecc2a441878e2a061a387c713030d1c0638b81868dd31c440c346db8e1e061a09ec7010279021e374808680171b6c005528b80864772179c31f05e512fe28e84be8977147425d44798a3e11e223dc51f08f510e61a484388a5b146c29651a988ca46a293bc1b524ed4996193926486bf0d2c1af41038a4a040a29dc5230a750cfe192833ea35b0d2c8d65245864e4912929c35124a5486e2cb921a9b7b1b1c6de52318b5e48c20f4c0b503d148561a79214a42f0d3c90b5107869e441a3dcc31f0f71482e1a7920a8dc70d1437151f5808247d21aec34b06b9479e19391e6a38f14248e3422b865608aa200c52908014a261a791ac89a31494268435986960d621e9c34f07a50f461a783d0a38707448e143fb8a520fea1fcc52907f10ffe29483fe857f0ca415f42c386520b0a162c329058911061a88440a4ab0c9c17c42f7864e0bda0f9c1cf03e507be0e781ee83eb073c0fa425d83a20972130c1d104c1110e1a8844283db073c0f64385869a0e12248c5270921123e293848e891b149c24642bd86520af2160c329058109960e8826484bf074412f426383a2098a1c3c34d070d0e0e1a6838286ff0d341bf4381869a0e021eac34f07a90f5e1a783d6888f0d4422344898a4e1222245c527091514de291853689b3149426c44d58a4a1352269c52509a5135e29284d6a37f0d3c8df45358a4614d2299c5230a6514e629185388acf159c92a51ef8a4e47ba378c1d10de147f619491fca50f010c8e7528582561e9c37dc7dd0df54a0e7f7846f1ff1426e8e283bea107420c7a0909b08ca422a940c4f324ad1c963ee87248e7b1f7439e50958c0e0d5c3b087d68deb033c37a5081a102425293fc6f30fad49f62ca8642a4f7074432d865504c902c605a80b100510d5e1a18356a4f3156400e81f0a4ef146c363852ca377052c8dd520f8d8e128c27a80ef24c2483c9375275a4c61772939d273089a119c2318f80a4e749cc22d84571f0549ce7d1846f22b149c616d82cf146d11161a88444a10749c4841846f1e7149c623384631e6942069388f3708de4202938c45b08ae3cd2937c1a7060249b609b815ca4d7116c8ad526988de116c8ae470d8eb21c3292bc1b524ad499e09d8653085e)) (q (ReplayFast.packedGroup 6 0x4b6c68293af0bae4ec6063823ca75f0fb42c481fb0b414b6e1f681fb0b120eb496d53ad86560c9411e53a380924e8a9d5c5870bb20e4c2d153a387de0daa9c1c2eb00054cce2c385a29c7b07bc2a5933303d934960198d2519ed11d614281d880df00c41ab847500dd363e72784691c790fb66c783ed0de31bc42b985711ab51bc66f7857f1add0fb66c783ed0de14dde39181d4a46f03540054e03864e0ca46eec0db04c9361e9c18b3c9acb09c46e54d61801a00640824d5f864e0ca41958d6103d9343601b81d90e36474c91b43ed864e0ca419583ed1a1a357c6b0c01904ca155c0f74d5f86520cac0f64d119ae6389c6a380370dca11649764d0d9b4e34261f38dae99fb097c12e85570f5700640fa4549864e0ca46fc93931b4d0fb61f68def1c8e15241f08e108a93361c35c819d06520cac0f7855507fe482a1f6cd5f07da4ddc68243ed87da4ddc68f43ed87da16b467e43ed87c21eac1f685e90a911eae9bb8d0c8a930ca419581ed03de4ddc00b85551a220f5c26083eb1a2d0fb61f083431ac207342a487671b0e0ca419581ed03de4ddc02280170aaa342468683d5071a0fb43d54d619b0e0ca419585850b0e07d40288d0899fb4ddc67e4d5f839a361c194832b1bba081c0f681ef1ab6357c6b98045002e15542ab858506860e9c6a885ad07c235841ea83ed0f561d9c2a485e9274635926eecd87275637741f38e02a757191c9d2cd5b07ce35ca9d1c32906560fac6b584c1011a111c1eb80190aaa07d29d0c7232371191e017839b0092191c3b287ab23721c84373840900dd191e2c3839b0c8d363e37883290656363c2a581eea73f00bc13c86e4a62f4c5c2d253998b5a1c4a999c00d23a13496017802d1a4946d600891dc9b3300348ee4d8f9b1e1bc23edc0cf04f635f493f87da9afb15bc13d8d7c9b2b475c3b54d918ae64b6c372464b8c9646e26bec5e31af91df63be87209b1f0ca419591dd001a07b26c4d333236a32142048a069b0f0ca4195859700ba07d21afc3b306bd360603c8d29802e0282378d3a50de234a435c819d0d521ad40219287251615341ad8d9507ba361c90583ff076219026a7c58706cd1bc66a786f11b3236046ca854d08da363c22d8d8907ba361c6c1c4c1220d36066a786f11b3211bc8d68d828de3360431e86f09b1711f46bdc05307091bc66a780eb0de24e9c6bd4d819a9e362c23293aa9af7360c22c8d89273a0a626a7d39f27421c7c3c986f104ce353c01987210de603e46c88d7b1b3236549d393a29af735ec3788267273218241878d80a7530c041878c489b2336446a753a19a9e00cc9d08d918ae636429d0cd4f0de2099c8fd53978b0235fe01e91dc9afb119c3034d7b9b0235fc6be93a91af61bc46a78d910ae6099c01991fb0e3e1d1c1938325062630bc0778a7c9aff4e746c48d7f272e36646a78d910ae61bc41338d7b006647ec39086f3273e4e849d680f8a7434e5c6cc8d7b06124e849d6c4592757360c9d3c581235935fe19393971b32353c6c886f1052635fc10293aaa72f353c6c885730de2099c6bd803323f61c7c3c980eb0bfe4e6414e939d1b12116c3ea8d949af71bc469493a7052e0a446be8d811af60bac9cb53a7a74e353c6c88d7f040a0c9c9d5c32516b54e9e37893a7052a35f46c093a985d635ea9d3c6a90d6a190a9d2cd9527470f9c6c153a18de20c943098c6ea733178c9cc8d7ca73f03440678d891afa4e7619383292737039c2fd8264a7330c9c19485df0bc209940738d88a72f36546c086b1064e1aa41928d990d0a19c461b53958f8e16ea001c003000a086c395824ca72717c412f4bcb86022f2a572d1df070d2b5e56c8ad706062b921b6c39b0b0e01241b65237871a161c91b537f81ba04129bec58126f70edc1af5379976e298c1688bcc8de30c9c194832526fe353c9be8d7d04be1bc499393790be236246948bb5167a366408482db26f54e46303938f8f261c7a9becd4f06520c949be8d4f26fe0ca41928b3d1b2208149bd537f86520c94173937ea71b178c303538b8c0e4e263ec872323f54dfe9bf8325270635fa9c3cb45059e2f429c2c5ef24a54e0e9c182cf05a629829c1ca4905a22d029c0c329064a0b9a9bfd3791afa0ca41928d4f26fb09ac9bdc2e71afd4de6193832904be4c9c2f88d291b320a3c6a7537786520cac9bac05103d94dce18687b2a6e31cec3a6536fa6de4dc46428415140d4dc6214841114014dbe5048c87082632829b6cadb17c60c245e047638ec646e22fac5f90be94dae328867ca6d306940af53678b020d629b2c6d725194d8e0df853aa6c3064426c52afa3be0ffc1e692aea6bf053c33284d4a6bb1b4c322535b8da64d5a948d29106714d6609b865105e51ed60e087b4a6af06ec29b5355837e47aa9a9c61f02220ab29a8c4fb17114d3e2bf8356a69b4724014825105814d2e08d8490a69306bc097534781ca03840cf534589ee13e42788b28a68706b418686c105ae0cd2964c6c10c9e13ac9645341864e050c0cf52ff816e171c97f533f82860bf299ec06725d14cee27984a324ad4ce62e980b907fd0aae08882aaa66f010c082528f836a4a3a99ac65325614cce202841f082e2802998c143248948be09c84e9245d1ba637486fb024d4cbe07681a302b91bf637e873ea65b00ec03c532b84821ee2994c24105e5) (ReplayFast.packedGroup 6 0x48a419a46e1808e1b82678c2670101092639a8248980700ec926810483af15cc0eb4bc38ae646e25dec1b50d8e0ce486c927697774c7c0944bb381b6098a2c5cb6905a22d4a1b5c04b0b160daa526c5e1149a47ca5cdc15301011abe942852c8d4f1abc35385230a4a1a142864b998be2098a5aed3a70d092bd620e8aa8949b49fc30449ed8be218624e6c5250a52485a3f0c6c506651f56963867a8f430374221477d851e07623a3c05307011d16366850b26ad1ce659484e116451cb6332814f05f91c56187830914f91c4602e92a28e1f0abc85a82608dcf1b4434fc6410cdb1acc2ee466b896614ea2f3c65909a117960e387a08b434b648dc4549863612fe36886ba879314340a285168687051426c431b8c4a12d218bc58707364e8a189c2af03e50a9e32d8684854b0eb48804221855e098210ac1c70429087e0908108842b1df43d041e38c624d2a0f0c7450e39055e0a582f681eb0354138824d01ea47ea001c0030a82075438c91d90e6a055a001c24900061ce438f81d2819f00cc17580cf04361cb48ec87390e3209342a091fa82af092412385470012086a09ec57f006e47ea07ac7350e31034e0d392f48107020c6e5808787ce3762041d3a500da021c041806d1b4e09c41f6832706520cac3738d9c810734cc0198da704e233b414c8df30af247ec38c87210e3e1c748ec87350de61f1c6ce8747058e033c1f6831b05d616b409e824d048e085c10d866d0cd6179415281df0442087c041869f01ea061c0d180d282ab0484038413d819e0fb418d82eb0b5a085c10d824d062a0c5c12385bb0442087c04185e50bce1b140ab82a5234d021e2a48299053a342401b857f04ce47ec38e87c70e3e1d1c38c873523b21c8c04381551a560bac09e8217042a151c0e4c009049904f617583431a8e16b409e821b0012091a09ec3ed03c60a9c152821f04420bac67181c9063616b410d87110106179c09e85bb062a0c5c36281a7234d04f61f681df05d604f418986c107da078c15382a5043e088417592311a6e338c0e48327063616b433a866b04361c446a0869f010617a43a581871a7612fc0d884c115ea02744f6413d864e0c943ea40d385d61d1c18981ad0d820ce43aa874d030e1c5406980830c9e04f20aac0370afe099c8fd87190e6a47641f680cf08ca05541758247049a0a9415385470bce085c10d81df0442087c04181e11a5d03d61338327064a1f5407a41e1864e0c6c19286130c7a2d8c5ad8a4d19e219b40d691a682ab11945cc408784ce15fc01b89cd0fc247ec067826706860fb40e4831b06520cac19287190e421bcc07c815702aa16841808c0b173a0a9412281e303c21c4c00583c90152021c672870e8b430fb41938329065616823f0c3ed064e0ca419587e0939b0fb41938329065634ac3f0c2eb0b43300c5cd81df16b9152619385490b4234b41388bc305d634aa2d0c327031e0654192828917862f44180830315ba2fc40b9809d0a16275420f8bec8a931524696846f08ca36cc6d585a10c7a36922d0cd2d051215fc01b83ed03ee076438d91d307da36b46d785890bb216822a4c3ed064e063c0ca8329064a09c43f08d2b08de119468882a317662ed42a4830302e62ef404e850b139a107c5dd4d2f8c7a38ca688cda31b362e6631e8da08fc309c41f6832706520cac373c2eb17322ecc0ef8b3e8b6f1e4c3e44549864e0ca41928bb3176a0c0456a40f7861230ba036d3a50de215242db87e100da4e741f681c90dce388c6f5939d1c461164068803707da0c9c1948e4b0be234441328dc11a5e004400c81f703b21c84379876101ee0d5c08f838900f2346a6c0c0391b01363e008801f014134be193832904ce0a0c12f85f11b9133de1f38dc48fab0c3c5ad46e787ce351a036c7e10b6e01b405e83ed018e33dc02383a10dc101b63ea87e10a920fb401b80bd03ee0a0c0ec87210dce01b46c747d58fc216dc2a48de51a5e370401b939d1a22388c725828f0faa0762697d39d1a7634bc6888d4b08ae02f41f680c719ee011c1d0806e9bd70a3c3ea87a09a230c9c1948d109bcb0fb40fc8d8f818e346a688c5f10526097a3f0c5491bdd1f562f0845b272101b6023811f00d91b9622d85e1240116de9ce83ed064e0ca48e08e0301b64c9c2ef8267052216dc6f28db703ee075438f87931b9600fc6fc8df30faa114c8fb8dea8b6f0ca4193932704ce00dc9c4939d0652470406d85b7064e4c9c1338e030aba177c35881950c0e1b9426a8e43220e0f7c70c46e5807e47da2dbc03f0b6e00fc22b846923ee387a2dbce2b08a247dc721454987da0724193832903f616242a48343006e1f848e08e0301b64c9c2ef82670dca1c64390871b0e261d848e9803f07da16241cf83570b4616dc08081711b1d1f862a483ed03f64e7419383291c4e34ec3f084571a9617c412f8267073e0f9c68847e1806e0fb40fd832706521f846a585f104be099c72747e1a73a34ec1a183ed0b1207ec0e485e11a560e7c3f087130b5a351a727c6e50e421d8496d4e278a92393c01b83ed03f61b949ce93af07ce389a9d7c7210ec2116496dc39f06ad393e2a4803707da16240fd83270652099c147825f0bbe17c46d191b906860fb40e487190e2616b47274549847e0c9c19492db04ce4c9c2a4828f1a654b6e1f681fb03aa0cac192871b23a6))) (q (q (ReplayFast.packedGroup 6 0x50ae127942b05f54ebe9d791eaa8cb00e403c5463831214e2a30c6ad0d4a1a12a2fc01300420282694c00d1a5151761838aeea7df1ab435993eea8b70e349995459860a30b2a2bcb0318660c2463d545581ba0402a29c10d055151461818aeea89f163c1c34fe99e6209ec7f4544d8be2098261ac0af07f52f265e48bd7186a0c14582544b84f23d52a24c407163950c602c9430a2ef45dc1d683931de145de785839522ed511e0da81a9035e28eaa22d44507460ebc7675445a23e0e9476d544398fa0c44582511ba27a446c1d38ed6a883163c1bf45d58a961752a1fcc7d160a0c2461a4c17821e043460b53f1a7f24fc248dc91b0806247a57dc2ff06160c3457d5413951e068c58141638616504c978816298cf319c20e840718c917562a685d4a87b2ff41878ae282b3069c185941325e205625e4d43d15c60c045e4543d86160bfc57c543b86160c3459c54318d721ab435b86a5286150e62d883d4a86f246c435830b11b150d60458089033d26ee20f8405137550ce02b8382855709041555431a49607d2a17ca4301e629a2a16c24f248a50ae0c882c0a85316c490554279252101448f5425803e0402a00c0ef0a021afc25194008fbf138c09c87dea847314c0778afca843013c08e541f81da03c4575541d958a506e0778b44a643095c990541989ea5002917c30b245d5056a0a9352a82f077c9a954158dfa4d22a03c6bf280d504e0d3830b06695046396850ea81f155c2ae85d482f703bc0d6830f0a021ecc3a887550df61c2c0bd540d83161232a05c2c1057e045c0f853eb8a024faaa04c4b326a9501e0d784a301e213cc3575405849e0beaa01c1cf03a20afaa00c1a30a5a1e9c3d286fb0e0a05ee0bd812aa7ff00bc36e81d69bd7173c6f54fa99f52112c7c453fd807e04029fdc48d091204641c153f986a20d3424453f7851a40d2942c4a3035e03bc9429260a7eb406c1c79012a7e7048478e53f1a396123a9e6c48f279a12229f7c4d9032212429f6c0f115994fae33d92b3a56605729f4c6011f7d4f9e27e835501e2180409584730f021be29f2c0ef02c14f8e00f801901754f8612791fca7bf046c16253dd822211e29edd3dd27b62b8a9eec0ed01de2fba9edc0f1164d4f4635286b327a14f6635286b305ca190a9ebc2e30c854f5635f84f30a594f4e2178478a7a312cc32053cf83b604ba3acc4fb061e1d629e6c115088d4f2e0c882c4a79303bc71353c7a452389a933c1a324ce04aa9e2c50509ad40261d3839b20114f0e24e8cc0a783479408e53bf81c6067a9dec0af01160234715935907f5443633a867122194eee0a78147088d4ee601781d70736012436e53b782360b0a9dac4af0c914ece1d08f16a72b4e5438e53af8316123a9d5c1a727470c3c3d951b9a68e111a0bac0ed024d05860b0817502c505de01991b8826308fc155412d826205dc096417b82f605729cfc9c313764e7620889c0a73301640f9539194b22db41688b56a58706b496153898fd60b129c3ca59170e128c5c94c6798f21014633501fa03e408c80a83df20714dbe02e81f0a64b01649924a2d942610145164c25821e04346124ef59dea3c641c68eeea6b3016c24183849c0703b4701534b801e005c03e533d8c7a160a993c051009e0b12992c2b503e549de0168e7688f7187c1b2847aa1b303c409541cba3b2072a3acd27721b21d6280fd01f20220f8c805501f87c20fac80f532182860bea84ac5e321290c4e2a7854b055e0c4c00c82648d1b073c34640f58bd203d2067c273019d4c7e2b78606854b15b415246e5851a1b92686c5711a194c560d5933ca5eb14049904e438742390a6a3c5731a8d36be0198daea5b70a5c9c052d98ada4eaa912c4e92449497e0d5925ea3ff0c8c8ff52a786124d62949c1bb25251ec60d392a68397072c3d847598d8e1d628e3c0af2149149629291c6a5a74b4c96c89170602220a96cc303061e218a969c903125e0c244324a4d88b62932963c5ad04314a8e26083d6a4ff137498a523d80a60ed491e52018c624c928fbc5072625453e8a7936ea36b051426a51a780b60e028a6d14d1de20e2c773514fa29e469c20784271971469e8a78a11081a28b28a7c4250846102c50951018b1e0e0a85ac057033d3bce20b841b083228b2727ce4f1ea209c47954e4f851209cc7f14e4b9c96393c72183931dd5393e7278e4b8742392a727ce431dc1392e1d68395229d390e1cf838b1de537061f681fb03ee3702719c5f504c538ae29480af033d389e0d6812a9093073c1a685972419211e42388490ad1388e0d381b1035a261270fce1f1c462f440768a8a9c4703cc0778a609c3f28ec56c80f115fd386673f8eb104e23b5a701c42f09d23e926f7c2ff06022b8256fc2ff06022b7a6f5c5cb0ad11b660e086d90a6d379604884c907ad376636486409b9306e49044dc5834e4b4a6d9c4430a9e46d2526c033051e293239cc73916491d8e3b183569b5f0a0c0ec4dad807234ea6d5ccad1992104c50e4da5a70e2ee2353d3a70d4d368e2038b7c9b430ef425a476d8eda1c826cdc56b23b903e618080f883af00bc0eb4a5594ae295424a8a529a8f081c0ec4d41a71e076269dc0511a5d34de103939e8c970a448ed40718c9601c2699c03f020934be06380769a5b0abc12f4d2b8f6e167a688c1cb0ada4e62684c2d70256) (ReplayFast.packedGroup 6 0x2f42ec8389076610ac691954b0ee91b7e703954f1bf60234aa88d9b0dbe05c4aa9ce4507d239426cdc0431b3555461c98e4c8dbf553c6fd804301421b7c0638d228dbf553c6fd804300921b7c1038e4caa9f0f9c728424b8bd2092a36fc02f014202f436f554d8ede552e39181d6849319c42ba85ba83a707dc15181d300061c642a38248aa9318343088deaaa870ca431386baaa830174aa153f58c4a190a8d8d1b103e93f867f0828f04f23d2a804d54120124fd2aa3c9b300ce2922aa2ca6300ca2742aa1c597070555067418e77071a39e2a9fc06b00d2261aa9ec62d091d3f86792827b1fc154ee2fa825ea71715f49c555399596019451e55379f6e3e241ef8f9eaa6b17dc2f986baaa6718a435d85f7092117b62f685eb0d7554c666b83031895480e0569202aa5f077c3e541db81de126409581db08f154b60ae952b8e0a1d3c19855298c4618842b4531583620b449859314a4530b6c91455278daa0b946e455258c4a548e1b787ed03320ffa914c065269248a46de552186de0f02a8fd2292905547632c86550d5612c46ec8611279a0dd4906551b86de4ce2010c02107ad54663068dd8aa2f121c02d8384aa2b189424755138da654462598532aa1f0dfca20950d8b261aeaa85c1cf0455015e02b8380aa130c1c1868c2ea2d706c419b515da2d611548ae55078bde11028cbd19722e15416021835aaa071ab435085dca713046c90091ef26de4e22a80d23b083a28a2a7fc6d323d553f61818ac6a9f30d34a7c4a7785b60b3c53b547995922dbc1848b5a96730c0c59c5457a8f2515aa23d44721da0e2c87a4a4d8afa2932372c5750dc915de2bf8576a97705c4a5d546b835651aa9e2c6592789351e0178d46a8131b4ca0453218cbe4c829dbc631276d4dbe2cb936ea5cb0cac9725067a2063fc40fd9066a9f753ec10281ff1f9d53ee81881f7212d53e62c78568a1cb0f7487254f783fe08147e8506fa0de07ec7fc54f5a0d244240fd8ff2a9bb1ab435294dc841f083c392875087a316c41e854f3a0f640140fd9146a9e32ddc20e8b74a9df1f74939846508963eaa9e1d3c3199141d689e907503f63ffaa76c419199153ae20c8417080632e2a74d2290661534e02894c0899f13b427c8cc4812302442678150a927524ca695197a32e11647de54d782960bf27b9c5e11ee552fea6b94bf1e65535e22b846f1e51422e8388ffb03f6447a842d17103f6422a79acf251e6a07ec7c35011a10a40440fd916a9b47535c20e8da2987330e42038c3ea9a72c242038b129d333a64a69820703f24272a73c59103dd4f0e9e18ab129cb125455c53c389464f0a606cc0d05a62a3a607cc0f05a62a42a71c24f24c9538620c8b92a9bf12645c554dd8c261a12a6dd4af16d91b762b9839b00921b72a6ccf0b1d2e07ec73f50999e1a42640fc9032a9af2dfc2028b929d3b3a74850903d03f23c5a74ed4d71d0a07ec74e54d7840e533aa22d0630402437288dd44522355356035812ea2f70e9c1c7917aa95b004ca564e999d323a040fd8f10a9a740dc1008fd0a05340a4796845b20754bb609e857f006e4bb2a68d02104023f2aa67cfd5040240f2a66cf5b1ed6115c7b054cb87ba402a84ac0312129532614f94810535531e14f82af05394696a4d94990afa15cc8d24fd39fa643fc7418e6d03fe39ca87fd0ff040a07dc74d50ffa1fe3b227e9d4c7041207f41018fd2a98f41ac7e282011fe941ae10381f920d53bf61ec83e71df915de2bb8571207953161ec83e72045530e2b985790afe45baa60c59103e143fe0fd8e8c9b2316240fd8d90a1e343c4237845921fd43c6878845b21cd3c1e7838e5d1cc2115c7354f07a98211bc22c8f06a9833bbc22d8ee4a97f1164816549b83f2526aa5ec5e30c1152ee01f9454a973404c7e482011ced52de75581fb1d1152d62f08608a96741e476d8e7503f63a3a83cd079200608047e3507983f2081c83c54b1a01a3c9422d9016a93307e4a4c54af96c20c0456854ad804a0744080829ca9572ddc2038b70a9533b147f881f920cd529e64b8499153552961809490a947105c20c897aa943172c8838c34a93f10642018b7ea93b101464350a98c263762827cf870742399a7edcfdb0402081c7e04fdb9fb607e48274ea7a1523a9c1cf8eaaa1530eb4854549b808e1b72a4cc0470af21b72a4bcf2b023e3fc236ec02f0dba0762880d10127f6006422354678bf6519aa3dc0331cb9185e30b8582a82751eca0954958d5a1a94344547fa8fe316620e841918b1524e20c8403163d524609b80d2a88f0e7c1c990e2a827511ca09548fa68e110a9fdc6b30b1e4feca20548da3663282a45cb111b8a30f2a44c1ad10951ade35c86b72371521e7d284571f0952161f78930a9071b1419c548181b60402854c3a1215151fe62d841718f144a630986428f9f184c32245db8d8a176c3e79294a23b44741f283db222d447689483d9223951f61a6834b077551eea2381ad034e290aa3cd47906060c3c57b5479989a0c0459b52b38ca204dc959867ca8ef26844ff54758a2a14e294ec7eb03c5279e280929c934326844d1830913cd51ce2dc936aa8e30c141838b06a1ab434486f83e121a951be01c80a082c703b40b149a186060c3c4d0546d881232e2a35c1ad0346268a857cf59215e09dc7f65469883a27f2a33c0e7088d)) (q (ReplayFast.packedGroup 6 0x10ec1e683871962141c694443b8a3a147c28d8ccf2a9a3342215c47d09824a8c2ae8440819b0f9c2ec80cd02e21b7c69a87d108b63942066c0bd0a42146c06687790ee210ac1d680c71a0d03362f0851d0a3e10cc21d845b019a4ff469a477780a651922a2c22f26dd12ae1b0835f008a12aa254c36106be011425484ab87620d62254c34707ce0fa46f6436186be0d1c1f3804506c20e4c1d68ddf26f6342a1b0c34707ce01141b091ad1bbd0d861a385d906da15bc695435f86da0d1c1f385d90ade01141af84a907ba34ac6ef8dfd06c20d6401e83c089530e4c1d48dfe86bf0db41a383e709560d7c28f851b1bd2379c1d4844d176212a21afc4ab008a15141d683a906bd15161a3804506da151470e928b1a7e116c21987170fa21b946e84607808202340504545808a0db42a28467089a4a2c69e454586da0d1c2ec856f008a46943c787910eee1c5c3de87d30866167c2a2928b0c0e34f41478d6689570d1c67d83a907ba0db41f383e90f2a37846f684c11b0615749298d350956357267dc34707ce01148d68de886bf0d7c68a4bb19c8a10ca3e2c30f25950d1e1a38795808a46b21a3c3471bea0db42b787951b5200dc6ba47958f2a0f6470a479587ca0f147148e3f1b0213042ae92531bf6352234fce0d1c1252ec69c469d8a42147428f851b199e0dbc65a46038d9a4d522a1c5c707f912ae2b7846700660a3c8d2878f0f2a1ddc3b287230fa6353c6cd81d91afa377c6dc81fb09550d1e022836d07120e7c1c983ad07520d646ef8d071bd235742a18de7068e116c6bc454380a633b46c5847d0aae1d1c2209241029200440708079096a06fc715434788661c5c3e885e10ade3532022c583068e011223ac6cd0a650d1e020838906b501162c1854d0ad60db428d804508ea176430183dd0a860d1c6b191071b06359c6ac86710d3a05c428385091a4e116c665469d87ba358c04680410a42146c05080bd1aa610ac2d687710f8a09221a3c20703ae11d42ec83468a8717641f48d6d040e075c38e871b0f8e474c2d185430492374a301c58306da011434e860309262ec436b869e97630db42c180450d3a180c249876f15cb148428f851b19621f262e387738da217723b7c6d10ed318943204603808a0db4249858308ea17642a585210a3e146c301876919423354a908cb88ed3010496283c127a25024a7f86d3031a06ec32080a11a5218940468ae48c070db42b5854d0b06011423a8769092617642a9855107d20f743b78dcf0ce20a2c6cf85ad0b761f243e2879323a6180c2a2859e8edf010428d808d220e1dbc06380a1220a4d6c6e9867119bd1dbe883808d0082360c3b785072aa11dbe28f851b194233541d9954e8ed31764020851b018e0fa41ee8d6d1ac602348838d59014219c4283850919bd1a7634e8d692aae33ea34ec54d08ea010434e87691a2a031c1f483dd1c5e382c0468d831ba2028470e867102a605c45268d3e8ed311d42a985510a9a01043b4876b876e0d6a3b4c0410ed2353c68583b106b51da6020851d0a3e1dac8eb83e907ba3464687835b011a482c6c192ff1a2600a42f080cd08751a762ec80410d3a14840bc81850a36365c1b18d4f0ed21d943b987b708561dbc96c83e907ba02f405f955703f6346468786eb011a482c883872f1a06028499c8509044619c45d84d979b2e555c6858db187624b126cbcd151bfe34de1d992c48edf148428d842b07d20f7405e8e2f1c1602348838d830142387428381711992116c69f44759aea153c2b584750ede38d223ac041240a1e3c3ca87910eca1c8c3de8d4f1c0a556c6a493a1005e081c69b84750b4a36c46e3858923860abc6cb555b80820a3c6a393a19b9a34823b7d2c51aea15ac1db83b11a42381401782071a9e4e843b7555980320402aabc0c72aab0edc03f5205a34a117c22684671c7e38a4a5d8d48a34b147c28d84a89a57161c6a787651a5537361d9835a808b35c4724854d06da01140a983e907ba38ec7098d8302e238946a28dd70ce22932022c583008235c4724854b06da011404683dd1c25011672485210a3e028405e822f018e375c68e828b240a469438c8d930eca07c49b780451b99554e148808088eb081423a554fa396122aaa6c52f0bb948f60078076a3e30fa46fa4e518e2e10ca726c3e71c7d38de1f28e3e9c5b00fc70dcd8f020137ee2378dfa9c0f13041ec8e129bf7148428e851f0a3632346548cbd198a0dbc25683b89b9b0da47004da988ae0d5c8f884329b0338fc70a8d831c5110ce28e851f0bc210ca6a6cd4d1af348f469a4d4d851e181a691c0c71b01031601c910707e60234264819f018a028236fc1711a6a1b946e644ab9b52486c6c24435811a00a21b6c36d0712553c9628dfa86db0db4aa78dfa86db4b147038d231c9a1b7c6a68e1b1c5a10d471b836d2a9a35e221ac51f0a36048422784ab086a391638b878e9c3746b42a68e5107d20f747228d831c35381e01e91dd1c9a1b7c6a6854d1ca20fa41ee8e451c36360c7168e072619554606380a09c0f0edc1d98e371c0e113c6a78d95086936be044808d23bd353e290851f1a9d366e1028dae886b147428f80d108690db628f83b70762348c1b68e068eeb1b5c3f746df8eea386c36f8d788eeb0f7472846dfaaa61b7c046954f1bf6010c290851b02e202847288e4d2a0a) (ReplayFast.packedGroup 6 0x314022836d1c4a033421991d70ebe0d64062836d0a3633ec6f8893b0af60d5c01580288edf00043c1469d83260fcc26c4471891612240cc86b307fd061634e80010a3a147c3b7818508e2334a3cad4ff0c4a50320c2c001030a1e54246818b29fd1e5600086a30a6647b43b78514866b4bc419a4021804215a23b7c001030a1b349aa91eb03161dbc3c1c62509191dbe00080450a3a147c4b489671442106c2108c9519a232bc3ca41858002147428f869d030a1dbc669923b0d9a110c9aa8d8e8edf000434e818508e31b4c1e8c75d0a3e147463891ed16560c3c1e887050e9e1ec21e8c51d0a3e2ad40bf817913ce32f20c2c0010d3a1dbc3ae85210a3a05fc0bc8d4d06de12146318ca9030a32dca7f86d326ba06ec2998aa5058e2c6c26d80ef061e54b20c2c51d0a421dbc1b6804500021a7469a8d4d06de32a44a4875d18c6121421683510a3205fc0bc81850d2a48ec366920d163614cc9aa91eb09b6283c0c786bb154a0f4407792f90d3e1c1c38487050f061bb43a78471017e049419c4d4da9fe062ca8a4d358aae32bc8f586a308820dd49e64caf8a42147428f818b031a496465783710b9e0ffa67dc001018a34d25d6c30f01a51dbe28e80010d3a34f4515851f175a1dbc64a4bad8a3a0db4000869d1a7a28ac36991eb031e011467d8bad0836286267dc5210a3a106c5074bad8a32171ca9a8bac945728ac67d8c9e9457106c20c8a2a9a7b1b4c9aa4d359c620e746f84d13831a53fa67dc42114092eb61aa925306b237a42338d348f7b118c6f846df8d4a190234ec51b0a3a1a7464e8001018a2af466284a51c611a7628d851d198a146c28e8521196a1a7499c8bad0002147c6679201184e01141b686df19b610845148c35015e0ffc35985b1091e0f5ca18800f23ba2e3c0ef8d8d08c6361236fc5210a3a146c65a851f199e171ca9240018a42147428f851b000233ec3de8ccf196a1b7c23e83f9186a171c514842119b51b7e0008cfb0a42147428d87bd196a147c6678d0b0d3a327468991df015e1b7a689c51b0f7a33ec28e80010a3e333c2908cb51a161a7464e85c70ee1342e1fc83fb0d6633ce0cc84908f7b0004062836d1a2633cc68587bd07f20fec356819309b1342e68980011a160fe40008d131a1630d41a88cfb008a146c2e38d3d087a34fe6f5897b0842207269ec51f0a3634f466a4d0b99e6342c062836d076237c42348e071c7534f628f851b186a34e62108a229a57196426c4d279276106c40e4d1d87f20fec35693189a33053c95f4d138a3633ec290851f196212c4679c00119e5339e1ac8ce69a1f147428d8cc49a1733ec28e851b198a33ec290851b195601140008cfb1a16146c68783f9069a25745d84d0f8b8e01140008cfb1a16343c28d94ed191d343e290851d0a3632ac4ae8cc512be0dbc5d893ef087a37aa685ccfb1a07147c28d8cbe8a873394290851f193632cc20c841b19b2150c5134cfb800212cc679c04506b203146734cef8a42147c5868b190832106c5978543135533963668ce499cf384c1ec8df099cb1414a3193c499c30f746fa469f87ca115c1ec846f0d3d2ec61fc91df08fa0de40c9865d09b11f4e9f783f88cbb19743308568800300040628e3b0fa6011494447d387ca37c2343c51d0a3e1b4c29c928d037612ac64a8b0d079e13fc95b8d428957147c20d8355135613fc6f643698cb21a1a1b0ce01071637c21a3c0af07fd0006255836d008a03141a384c10f7a0e24290851f1c0238941b083b71be215ec22b8da9086600041b443619c4a1ef470083890a42147c1de8d1d06c2012421983699b2a0da23dec38907620ed468e8df11c4a00c42bd8da8868f12ac1a3851d0a3e146c2598cce8f2b483492d44ab868e148428e851f09561e546578c950832106c66891c714411e561a384ab098201141ac80c506da147c7128e011be2115c1c58c8a89570d1c1a785210a3e146c3ca84c70f7a12ac6588c9707e21f4c5d8841919a92ec628f851b12d6011428c9529097d1f4e0628cf28957132426384c1068e0314022836d0a3214c429783590fa60fcc1f88bb126b235ec0cf8ced095600c46704bb18a32164c67986ba8fa71464679950e8f7b15541e6837e8f2b0d1c28e851f192a1e4620c841b19a208e4510478f8a3a146c2e384af0eff32743b8c41919b50d7e35983f109210d1e1af8347220d15261d08d1c895715ec6778ce1074236a21afc36d018a0d7c26084ab08ae3892255c36d018a0d7c2608e2508661dfc3918d711bae0a2c09e44a999ca339c62282eb19d5120e00980250201120600794248877528c49d4361a516389422d8d4486bf031402284b106b237c21a3c5b30b620d1c1e6835f07ce011429085190a3612bc2588c8506b253ac676854886bf03147244347868e12bc28e850d0a1e108404e9500868f16cc28e851b095e336c92d850c819b38941ac84571be103161b6851d0a32146c1a385d907ce0d7c1b084a9095633b41ee8de1011a10ac6f380cd0876120406285b30b621aec297848306de0f3464e86df883628a2241c4b11b1103162418ced0a32146c905910707e60dbc264819f0a6205bc0628d071aba0eb41038b7488773784046842b1bce10ec905910707e2147c28d86df15ca335236fc51f0a5e141c71685dd1a6a116c660443b8a42147c28d85550b62)))) (q (q (q (ReplayFast.packedGroup 6 0x34c221fc0ef02a6147c28d896b12da147466786990a3205fc0bc8695065a12ac66b86592a92184c5fa808105ae338c69886350d750f461b380010a3a05e434a851f087e12cc3ae853323da4d5426d854307a22ad46388b2b19a6184c5f9816385ae058a2a1c4db06ce00042ff869902fe1a5428f85050a8615ec5208a8d13260c3c98e93688af70d9c000869902fe05e434a851f095626ac21087ef165d150e28f8a2708421fbc66c44ab8bfe1ef418783090e5a30c221fc367000210fc94993670f8a150c25583670a3e106c20c899304722ae2255c36700024d9c3e292930c660d842198d7b0b9e12ac2bd8cee89570004219806109264a4c2ff8179030603bc09486f90f0212ac26d835508e512ae94684aa8a8700049b385ff0d3205fc0bc86950a3e2c3431e8a9901de24dc2a18c9b0a0a1a1a49bc7bd061e48ac62a47c5a52600042ff869902fe05e434a851f0eba14cc282869f18aa2c3454c8c9b0f230c3c3de443f86ce147428f8c950a3a0d9c28f879086cf0d9c0c68199015e10fc3e2851d0a3628a43f6841b19391fb631284b10fd915261dc8d7f078110ce21985491be110fe1b3818d087e1f1625791ea8f1f000471783e51bd21604944443f887e0d9c31284cc8ecf25a450344858d56121434e44cd815e06740cc85190d7613341a6837907e60dbc28d8d270c521972266c491099a0fe221fc367015e066400086b307ee0fd4247849106a217bc25785c70a3618a469f4433873e0eb46834367886612c41b343f18f1e1d9a1e7c9c108422e4a1afc3cf069e472c014843f06bd0d9e49b8367086600049b385850c6615ec1e7834f00024d9c28d85c707e210ec1b08ca10f1e1b8c3e24937895e10ca2bdc78f0af51f1671f84c106be472c7148df508b200fc6a447bd8a024c744f3478f87ca47c22bdc57b0a321aec26387679c9a37b22bdcced07ce33d21b3c43306ce477c1fd836f0f1d0d9e21984b10866000428e851b26ce0d9c23e83610af50d9e1b3876708651de62e7837907fd0d861b0839f0726377a3b8c16702011d9e000851d0a3618f42578abd193a1d9c2ee87708edf370c1cf8db88ecf32744b9834f07e237ac9b381e30c2a511c61382cd17ed0d9e21980010a3a146428d85f106ce12c42bd860f0c7a12bc5fb91fd157a309c1668ce91b8617b41c983f11b750d9e219851d0a360fec1b783670af712bc64e43678af61d9c1b3457b80021dbc1d6839f0af51dbe2a78ce68ecf153c1ac457b9bea4df469044338002147428d84330af61acc2e387670bde11c4246836f031647ac3bf47678d664fe42e58001279a0dbc1bd83f10ece16048e8801329f11d9e3b386291bd515ee21983ff06de15ea34fc69f128237a22bdc00126ce14742bd93550bba28aa2bdc51d0a3632742bd841b018e28a23b3c51d0a36004c49b89730af64d5403c44338002146428d843323be0ffc1a783cd06de0de43b383590ef21ef42b487c51bd21dbc49d8941875237c23e2c69902f2146c1aa83e512761d7429991ed0a0a246443487c512811ef62f685ef0f791de621991df07fe0dbc3b383e70ef11ef62f5819b09191de68ef83ff06de0d6428c8ced1bd21de46f38485099a1aea3bcc51919da11246f684c70c4a1aea3b3c0010a3616042ee875f0ece37a46f883a90bb232843b7c53309821e523b3c0010b020f9c3afcdf51c6a112c22e8e29098238fa219c0010a36171c06684330b0218a426083f10a6625241dc8ca10dc638dc6fa46e387ce17646f84433800203342f786b327f2172c2e784330ad11a7e1cf839d1c6118a600085810b0b0d9c70a83d91be9033635980cd08e110ce00991dd08664d548f6945e8867171c28d92fd0875011640b8815018a01143598deb087a1232022c65d0d76477c31483cd0ad100ae0bf869517590006000802b0ed201121b6c42114190d9e1ee83e71bc1061635286a32a4500ae369802a818b155c2ad837912cd011601586d30056061400085330a0a136c8f6875d02fe1a5428f80451642330c5d68c68808b00040c280c5008a0db458d87bd0d3e33846f0402b800203141b683670ebe1dbc015851f0a3610cc2c2876f0002147c28d86e28b0b1dbc0c28001008a147c28d83510b0a1dbc015851f0a3610ca1b3c76f0056061400080450a3e146c631836708660d2c28f851b0b0b32fc21e895d12cd0d9e000876f00560314631836d06ce1612371c471197d161628f851b078210ce1b78cbe86cf0e24290851f07664ce47008e2508661de43b383670dc616149568d9298c70db40228001018a2c6e9458e3108ce35123b7c045235a1dba552c1490051288631284888f7b1ef4231845f089a37b42608de68f7b37a422b84691c3a1304717476f80021dbc1e1802a8edf0db402280c5000235fc290851b19561d7e3de8e308057146c290802b0ede3212015c1850002011428c851b00560d443af843d0ede24ec6f58967090a0de432e8569079a477c0ce80af0d76281c3688969884232824b3cdeb07f20ffc1e681992a7a15a24a4c9491bd20e2c6ff494987220e746ef476f808a0d6467d475f8a3e146c3af402b8a3e146c015875f992e106420d8cd50472288a2bdc57b1bd20e8468a457b87560e74683402b830a0004238802b0d66033635683f126c21232015c1850ede06648ef83cf022a0004238837b069a) (ReplayFast.packedGroup 6 0x99c10d808300120a5c242824c8a3316b46f944cd80da356c6b2806d1ab60fb419493811b6e07dc1518b3c80db01b46d344bf8b12168a254c32706520a4412e44858bc637e221dc43b1f62459c22c918e88773ea4232844f22bd10e60d681b1132d10d64e68e0f07ba3902219c01724790fc62148b7c879b15f46a094b481a3034422d85e108710d9e1b38f5708ae3d3a1b3c46f08b243121b0c041014105fe2b982070c8d05e626e927f25ee1f32081c1450376141c0b940c589d24c6a03ac6910d1e10bc23c84bb00e71e643c4402b85ca4822000c07500e600ac00085210a3e12cc9b384af19020d843a3843280eb00049d380750056485c2c240c18a0e4d6a03ac51f0d2a05e40bf85210d320004015807300ea1b4c29984c10b0901d6a7f81bb03121d742ff80750f2a329c6308cb315461e4458c40758a0a040a039c0c10a3e146c290802b196212c43128075163a00042ff869902fe05e434a8cab00e654643078cbb17ce150c55340738a42146c0158cab0182147c65884b10c4a03141ba8075163a01cc4a6894b0a3a32d400085ff0d3214640bf81790d2a15a455380ef06ce338c6a283cd19761dec65c85d91a910f363de83090e5a310a1b3caa719562c742ff80810c260a5c65d86490f7a1b541878c64829b05345524183807210d2060c0c50056060c28d8521190a1a7caa0851f1962000431e93b70ede2a9c0608c1c83074d9c00040c185a62df203ac51f0a3614840158cb100ea0d9c34f8c8501820dd406240c18182148428d802b0a3a32d4039894d1296000432e85690bde482c1a140c18a3600ac290807506ce1a7c64280c501820f0a062c5210a3600ac03a83670d3e0ee464240c180c2148428d802b0002147465a80c50a1201cc2ae86192a4e319403a83670d3e321465d8cab09b6147c65885ff0d3205e40c1869506ee03041f386770fce1bec5538b7d05b604bc23281268183148428d802b0a3a32d428f8cb10c4a198403a851919da030450884211972170c25f40c199da148428d894d1296147c65881b70126030497543678a42146c01583671b1246cc11c8cb886cf148428d802b0a3e12c465840c587e201d68d680738c521534905802b899a121403986f90002160401584a9030a0d9c03a851b19420314371875f191d03163148073890a00ac35184a927f206141b3807500e61a9428d80c5099a10ec2b483cd23be02bc7798766899b1b4401544a98952147c1b3851b12d625b403a807300561a943688cd5084210645118c97015e4aba254c3670a3e146c01580010b0201d424283f10d02335c3148cbf0ebe16e43688cd4890b000431c802a80eb00ac369802b00ea1a94000851d0a3618e436895250efd01d628e851f0a361b4c667407380561b4c28d80750a3a00ac35186a5000217bc28f8ccf00e60dbc64e84190da2336a03ac0010bde00ac35286a10d46147c28d848500ea13548da8191099a12a4246878f197e2cb427f8e21089e112c6a192871bd912a601586a10d4a00042f7807509aa064c25483fe899b00ac35086a5000217bc03a84d50312064c1ff853509530fc41d89366819b2c4454d80ed17bd01d601580010d021a8403a83670da218e4066448587f21a748ef40cd8a3e146c66a8cd7197e17bc1e485b9019a13621b3c6d3005503363af8e351c524a1c2278d4880eb00ac00085ef0d4a1a84351807306de1a748ef86390da600049b386810a361b4434f8c8f1942328c2dc875e80e733cc1ff402b80560d9c28e851b198a000403985ef0d0e00ac1b3851b00ea171c0668cc9083212c4647435f81da2fb203ac5eb0be2146428d85ed0e5212a2039c68700560d9c28d87810f8a12144ae80731bd62ec41e685690c5a13343bc40738a3600ac1b3800112ba1e0434385810fde332431484210832286c64780af06de0ef41ff807300ea0d7a242c68700560d9c000851b090a160437c92fd191d121634387810f8a00ac1b385190a36257424247c586a20d3c1a687d2890b37ac06289670cba15a41e691df033a121435d478180560d9c68746f98002160434f468780560d9c681404585c63722015c02b06ce147c3f78cc1083210846459409142d00ae25791eb0316063494d804523da1d7434384db06ce14745858c8d18a614140158c92808b106c34383670002147428c84af23d64d540c5818d031e286402285810c521a7c2608a0308e30dbc23846878a6612bc94683670d0e147c50b468786ce147c21087ef198115ee16f922a887f053c1e8c66505f50d9e1e8851b06ce147c21f8ab689571fa43ab8336887f0d9c1e8851d0a36147c6678001087e2cb42bd8bf501e21a1c66b852525ce338c25546878a3e0f4428d8367000215ec5fa8687061a31cc11b82351a723352343c6690a3e0f4428d8367000215ec37c86190d0e171c66a85b91bb51be6000851f0a3616045728cd50dc6376a343c51919d617b22bdc51f0a3610fc59685ff0d3205e434a86132a4e335c639857b0d0e1fa43ab87b305b62e2a343c4fd0cf515ee28f851b0a3a333c3969530887f147c28d851d199e17fc34c817f02f21a5421f8bf50c26335c3de83090e5a312a21fc51f0a3610fc639832501de054c2ff869902fe05e434a8267010212ac66b854386221ef2255c51f0a3625ac4b6851d199e146432c95492a861aec6118635059a)) (q (ReplayFast.packedGroup 6 0x159c1b58431112e1fc684b81f9206110c644b83cb840e08047e7436ba8fa536444b404b997a012c170947d06d6225c1a6834f21ee43cca549279080252121b5c897040608248184341847224fa025d47d0696012c773900f112e0d2c1039164809751f446c8563004e012c1b588ef04c23f8c12089071ffe3f8c13a8e4f068240d21b5d47d009623641b5947d10820b6444b436b9fe20d44813834f203a23647ff83cb05fe0dac25c8cb087970b8c011436b91b20cb41868bbd286e250c3a2893c809751f402588d906d60f2c1388897040e44f21b5d47d00960dac44b8207040607e488182af212d0f2e1e58027002a04121b5c563004e0054130836b020a0f2e1a890c31ea21164499436b91b209c413b8f7511b209c413c913f11de236412089070ac6009c13083418ac6009c2a880150c324cc4083404ba8fa23642b180270096098470c404b9cfe334c762857f19a251f446c8e1928fa0d341a881e3126a0d3c77b8eff1de21fc42b1802706820abc1318e9705d2012c6588431085e0d5c3ad876500160f2c1b54cd386a23bfca3e88d90ac6009c1a6826b1d62098413181e305d224d4658842f1265334601880371cfd1f3e36487ce997b0d2c1a78ee71dee0f847864cb9835a0b6ca41492d9f6611648c849298d561a1248fc321064622d248dc34d069e30d2433c34f06a234aa406c49329dd008e0118929069a0d3c433880d186a509a433c429082624b4667891e8047008c43381bb1972333c335891a99730d341a78cb9125913ee27d81a90d7e125491292f70a59008e0a98023002a32f449682390141333e1a6834f17e532f61a6834f197310844068407186a247a631c22f18c532de28285e6996b1e043bf4cb3856e07ca658c34f06a2241c68c8938995f0d341a8810d021e23e40f1896c99530624904433f83720cfa631c22d18c5329e172922a8bcf0d3c1a885e69937326c28084fb12bd326e43984f310f920a6439882910d532562588c858c4a4fe2631c23118c53206079860127d531c62838c1c98cb189425793f898c7100448f892d082a2032200c5d3069a0d3c05c840098c306440c5817298ab464c22c8fb4989f0d341a785c7080130de8c6916308ae466a613c34b06a246348b184591f59308e27884e512e920a64148389003a0d2c00a87f900f2309a5becb7d004e00741a5801526ca4c4c3fc8c2310d601e44148101184f019c6138c371dd211647324c3788aa114472e4c2786960d447308f0108d63b92611c6d72a2130760a2932296fb2df44394bf38b8e0fe25e5c40512892df65be895f013a205c989842112c12ec624e8bb10c4a255a5d8c493093a4fe44ab4bad817246ba5bec09d083e205a5a7c24f00092cf62498bbc96730a2c7f14b2f86a22274446889f105a228c7018854827f04fc07d8172965717dc2204b21861e1d7a57dc75f15f62f2a58dc659088d2c667bd9005051e452a586cb0d05161dfa586cb0d1e6609d478f4b0d84e60a347f54af989be13e42788b2295eb13dc2788b88890b3f842424aed85ae0b345a747638afe1d8a572c5ef0c312b5e9ed8a4501e629aa55ecb2718da33243ac8ccc956b1b243244aa98c2a160a552d43f154a2be41878c4e954b0c0459c4aa382e24d6a545ca8b202a0f648114a8b87ce532a515cb7f08262e4a514c61f021e4f3c95c4a278da647b2511d00f204e11647954a198946335250bc1150f0526ae2f784468aef1acc35286488adb530c2bb90150ada404a4b9c60d0c2215a23b1c0370ec525ae5fc841f13b5161636a858492d32a4c1838a7c92cf0c4461b42a78d9e0a9a4a7c94f1f62118c7df494f88ca11bc8cf4821904210244a7494b87ce0f748ab49499f0e119c8b849419e5e09cc7f3493b8812319249bc40916f91f9e04b84808fa708749b7421b8c8e2a2a0e4c2eb0392086a3e2c41315511f0e36984af26a91ef631893de890b121480b47998b66131c1eb4795aa6a111a3c8c5810c311e3e2f787898982111a3c0c27905160a3c7a4477f8efe09dc14490bc8eff3df41388f568ef70c0494b4779a53a47f23b7c54d0aba18623b3c20727711d7e56b8afb28e22bb23a3c589262d1ca62788bfa8e034ddc3ec45278a4e4b7a37cc5f504c91b8e11281f08cbf4cc417d865f0c311a7e0df808d07fa1a9435c85cf277a4d5234ec321021a1c0234cc699157e101c5534699880a2bd234ac19105f51a1e360813909de034a323c6870c8d1a3e259875c8d0f1a3c3438aae8d1f08d421489908d0f08d44c884270eba12cc54b46778cb6489a2b8c6bd28e501be0238571074e01ba323c237156118a62a585570c3117ae36a8dc8808b1b5402245a3817254d48dc458585c6189c3244547898611022a1d0f1299914fea3381e28a3306b4985424b81aa092a266d3c1033d12167f090c104ee3e2a123c57f0ae643b20ead0e921f611647b141d3a4024dbc9db406d8652044c9df80058c4e0b02001cdcb1b3a000c175806c800701b426682671ab60fb40e980051b6e07dc15181d50a7e000a002c1d3099a356c1958325000a1f0c123802f0106341406382971be608f46fc85ad0bae0922123c4cd04ce356c37891fa800b13341338d5b0e6a121429f854723f6001412641d3899a099c6ad83ed0e321cd40e985191b6d074e15181d3000a091a28cc7190a32121639a91d9099a) (ReplayFast.packedGroup 6 0x2164420438b8da219021b2c2ff2585078e1b2801505c20b8c011834d06a2078c03c8957003a0e2c03e804b0c7a10c40d6850b12de22ac472893f021e01ac09784b929d1142e00a801d00fa0d2c1a6850b1c962362285c239004606b403c895706960d3428587510df6210c097812d021e24d4804828f1de9210e421880f00ca225a285c023035a01e46de833126e60c2c28584b9108701ac03387fc8a1750dc49e89430a162df225cc34b069a40241458ef48863005400e838b00fa0d2c1a68e4b10810e2e1c5834b069a0ef411c925087170d94171802305c20d341a881e312ae213c4b788e5021e159c03c8957096625844be80f1278e36f21b2c34d06a2078c03c895719b612e41b2884f12de043c1c584b312c225f43638bbd250a136c26e8881183a25da1c5c8ab109e01e400e834b002a0d3449f807d00d6210a1b2c23906ca0a8c93c840124a20d341a881e30a4a10c41c5885500d6216603487f490ab01e41a5834d1087214475e438b871621021b2d251069a0d440f180790ac615442af85590332313c29284310716211c3fa8843108201a41b2438b871601ac032880e871701e41a5834d069e3af475f8ec107165212218d25100f20d3441687fd112e10c40338ebe88170d341a7840a86cb0d9475f48519d7e0e347644845871e0e9c87a44b98972008a41ec61f19e501e603c8835871220a600e834b002a0d34675440b986a102a0d0cccf113101e60d08079108214961a5834d037b49441de41a180f206844168839059e33820d0c0790342502442041a199c2189c03c82c712ae246c416884d03420b54119883524f205e41b5884510a220a441e41a180f221344218411109d01e6163807903425024292889705b606f2292c52508f30d2c1a68e4a8343068403c847919c106860d089570a4a012c1a6835103c612d2414c303250106f601186d5037a48223fcc34b069a0ef23a0c34d069e10342118c351299149600e8015034201f218fd3f5096a16aa0d0c07928120d341a78c35047208d4011923f05b6229c20888aa80f349444ab8079009505e6364912880f301e425984b103420b1c4ab8351063e1d0401182db1126227c44e88a7241e05e442a88a3183a149426d8d03115d1d0619684b98daa318c25c47038316482218fc2c708f2318c01185eb063d11e616882db111d0c7e0d0831f00f212cc258895719da11e416988eb11e6201c47888b510c2147c0878065014a04dc0778bba88f333b418f88930ffa227c44e88a71112215428f810f014a04dc27a80ef0db61c0c0ad40798e8249e400e801500f20b1c7e9801d002a01e41a5834d08f11d062008c63065a0b6c91f87fd081e225a34ac7410e3506860d082d105b6223c0d082d705b60b1c4468b4f049e14b60c882f688f3392c44b41a1858e318c01186d5241206f423c852d03421ff405288888a5b1b5425cd209031649e415141a188f20b1c63180231a2a1b546e481a1245621cc48f88f1021a229c1a8834f1a3222bc4ab8695114511e61638c6300461b546e481a12412062c169927911e20a8e31382c283eb1afc29641a1858e345401186d518c60d441a78d19004e00741a58559002a0d3408082a304ce48ac9048d0f0a22062c0d080ef1f0a3e4462a8b4f03ea3cec0ff8d0d1e5906864ab8027002a040468a8351069e3464011922b0a2212e436a9209037a0684631888510b221e443e88290ff24f5425887a70f4621d43c5872f085e043c23c869b0c3e1f2c43081dd06d50a8e1638d1500460d441a78d19069a0a8c0f1885d05b2009c00a81011a2a008c1a8834f1a3248ac2888b2e90bb239c42e88dd11b613ec91588e08547158c1638d150aa2186401380150202318c00e834b0ab20d4413081f52102234416682a310ba0d9c0778f4a91a3158c01382c71a2a154430c801502020d2c1a8890110c2234430083112245345601186d50cb648240c482fc9a1f343c26e84f510f1343e43e84e912e920a60138015020220a2683c4f3177934164ba83c71299340e181925699f706b4a414cf586960d3c1a8915522fa11647cd4cf3885e4f721f7c34d069e0d447cb83ef1f1d22e64078413085224c4667893e8817102c2118950863f0c7c19188b899df1fd448d884299db068c0d587f899d701f47254ce98faa1ec2673c24f0531338e184926c99c308d40114cdb92ae159a66ac23b103d334e1659416997b113c8ad4cb188923e02642c34d069e104461a893097630c3c343472b8bd21caa4abc9571762255c6428cb11082125c4224cb18932127c4994c85892632c21ddc34b069a4d8c1dd495792ae124c6424957997a25b44ab84930ac615442af8559108e129449a8cb1a81232c265ec9570ac615442af855919793346187932f25e24d0a5d8ccd112be2ec44224cd1892a12644264cbd8946211a658c34b069a0eee92883ba9937069c09c815c984f193c360867a92b7065c35d44b986960d4425c8c2708aa11ac8ac44b986960d3c1a88f831f323e8c7d684b908a2256a590c627057d1cae06a82eb049a1cac918496582860bda4adc34f06a2256c2f39323183a13444b281890d4214dc64d4afb986a2512483c28b05123eca21bc43721d11f7e5908afa8d2b1afc3ef45678096031c9284431913e0d9444c404b86960d348a6804a86d7093c15f82bd0d561a52025d47d0096))) (q (q (ReplayFast.packedGroup 6 0x3fc45b84b91162006c009823500ee221c3ff806503a2073c12084491d1607ec75a44b985ca065a23dceab05d63ad20cbc0ff116e074423d88b1053212e44668309032d12e619f848288f703fc45b8305060e215c19f88cc88f30a6c45841278356019409344498ffe221c0e8801b002620bc03b80651ce1065ea93885681ff074407f82f703124954350802a81ff07444b288570aca154c458926505ee23340c48193032e0c4407f84490c3211760e8877f200d1126192801323d110c683e900703f23b7a07fc85711620c440e88025002620bc07f80ed0f023c8a056c14f0159103e28088c0881b1b141178857116e0c0409b80d309fe2302205c5cd0455100620584010896113c7ad440b819647740ea4401a1f63d8423290e687170e2c2d5862705cd0fbe35586a319520bea1e8c57f0742526a1ddc0150da249d21c8c6330c721aea1c7c171071b023495b436588d6116487e43518b1215cc0fd85a4869f2fb421489d4869b1acc36f434b8c4616621a0d2730fba203449642ab8d821f541994233a29a0e74119423b84023f32119c3ab07223b820f1c463089a456a0dec45f08ba11248b041a189d2140427a8cdc820f0c245ec40ad83a20f4203cc1a7034a202a013c4d909a6196428b402380460c341858b2880472fc41878adc803b0074767839b223d00761c7838d1db500560118015020e02b44ab801d00f220d449e8c65126a2104499810f035a520c3a886fb025603bc04e886a8047007405680230802009c40784151261009e0118401003a009c2068812804f109c00e4023802a0cb4977801c802b008c056801505ca48ac0134015815a005441a88d8815b02b4083c41d003902b6056802312ae159c259801d00f22134657895f035a041c40f94830ea21bec71380ef013a21f2083c0ad0046255c2b384b3109a06b4657801d00f2520c3a886fb025e019445340ad846a149203dc1ad2a3e389a013c027003a041c49e4027803a108c0134015906a0052013c4270e82207a00ac9570ace068405684db00f606f4259801503c625b200ac23b002a255c2b381a100f606f40138267020a12cc1a8834f1a3201e41a5834d021e08cc489895f01e20d042a183bd00c20d9409680230dee0b8c39d82ab11f10d9600e807912ae1b141b24341803a01e431e8f670bb23da211dc9570ace0684056807b037a12cc26d81e3109906f625a8267003a158c0138551002a32dc08288411266250c30c80f10b724fa203dc1a112ae159c1338027069600541a881bd096624d449c8933020a2104078842f00f60f647c041bd8342099c013834b002a0d34119896d12ea24f44af8105109a03c421783ef129a246c0de4233815a136c0d081e3803a0d341a78411085233bc11981e315f6205a119c947123620620f1c01d0d8601e44ab81af021e03c43574107990a22e2056c1a1020e02b20d0c9570ace00741a6834f06a212c46328d0b1262104449e410786a20d3c26886a12646062429c85e7183a0d3468e8267003a158c0138551002a041c30c81a10822251443792f512a906862b182670aa2186400a8027020e257c4c092f510f902b64ab8567015a0684259801d0842107440f41a1803a108440740ad92ae159c056834d069e30d44ab85670966068400a802704ce041400e8c2319ea107468241a19796257a056c015004e099c082807906960d4449a8841126624e4078842f1ec23e047d2863d08d23eaa03dc07906960d3c1a88f971efe3d7c22b863d1f41012e1cd90e2803b012c0d0834103c601e44ab840b003a325403d8c63004602b411d8807103220043fa811103be5052056ccd509660eea03dcc95069a14948e38233281201ec47c88c703be02b203dc07912ae06d46de87510df61cf403d88f3255220e203dc0790ac615442af855900f6211ca0b883080f701e44ab92e8803b102c02581a10682078c00e882900f502b603c8957069a0d444a692030e621bec39e935312da1894248884d021606b4097407b80f20d34477880f238e08cc49888bf015a17040ef82230e621cbc39e874d26a61e7449a8c6512790076011801d0476203a00ec02318c600742ac81f3069600541a6823b100e01ec40081df1d263a6c1c68e908817103c49f804b1046078c47e834100f2255c427810d0862008c20581ad12fa04bc632891b0dee25bc4a8878708f510c602582351045103e025882303c623f40d0834100f2255c64a940912de213c4be861f02224d2437b86fb0e761d4420782ac809702f4928804a881f077c465879d18c5012e3fc80bd003a078c00a807b009611e4477404b802a007405e807b03420d040f1855903e601e4207893f00963a340ef8231117d012e4ab8015003a02f403d804b0ab207cc2b180270c7a10c46318023117e0b940ef826111b23a7c73682791d1510c64ab8015003a02f403d8079004e0d2c1a888b9036224f46328841126a24cc60b812f0c3e3c1c37b81010f0e31c46798938881f005400e80bd00f611e20d0c34103c622ac44784310ffa12e444b840f034112e60f183411156223c2928431864201e44ab834d238e08cc44c88890a4202b42188c952812227c41688a7021e187c9a481af113a1bdc37d87870db61e9c679813327aa228c43388ae88630d3400e834b002a33ac44b434180c21fe4218834100c211e2218c843105a) (ReplayFast.packedGroup 6 0x33e03c853b0e82033c4bf83031221033e3a0879f04721b7c18180ce8f3f11e407f821d047a11e404e92d28f3b22b418188908f37128c5de474188f24b4c3a089268a77021423c853b10ca249c23c8741813a107c405453b810a14ec441874112fd1b7e11c86de8e83027436fc41f104914ee04286c10d3a1d543a786ef0f5e14ec36f8741013a13dc3c0c0ff103a02940d880bf07d21dfe0e793048e8321ec27988708e1b0b6c16788368dbf13dc452469d866e4a3ca44453b8d82021403c80ff039e14ec33d869d114a21ec04e881d014a06c48b587550dde41e405f469d8ac61a1ea2f867d847216be20e887e8ac702742d78563083e1fea2d7c5ff03a205c414e841f1006180440a4563839e41dc80081fb228114ee32884bd9222218c04e80cf883e2022042c08508f201e40a992d30976225406788908977073ca2f8333818e52ca067c503015b1b04a48408588f201e40a992d3122e02140568239026e11e449789830d8a034a056c66b115902a622e94b2810b13fc4b1407988f203fc0e880ad24aa0bdc2b1864d0d4204cc0c4814300f224bc45688ff12f2220c16781a703be021405480cf097902a63cd879f0e7a1d5c9a98dbd290625c44bf8983095e14ea042c0ff00f222b42b188ff03be11e449782cf03a20bdc0a188830266021418580a8827b4e9c14e40a987ba02a2067c4db09c614e44bf4085834e073c198907b0eaa1c2c1f1815e80f3074417b81430ac611e407f83330cfa1a1c0ef807910ca0b3c25d81d105ee050c23c8865061a216c056813d0a2a07440e7905b209a3f4483480a90b5a021433880cf213e0a5c79d44bb861a03fc05681df097602b4174856503a200940e790911f96412482c85790b5a1abc223908c827b1b7c43b407981fe11e40e882f702860ccc33e85630d0e077c1888079015302b417481d10aa6073c7ea905f20a212ec84885af010a48c406791d91e7e1c64945813d211101e60568479061e249427783110ac6074417b81430d0e19c434e80a900f208e42dc892a8d3b02b4174856503a200940e78fc12086414c2bc93a7208e00dc07a8447209502a605681cf01523f5c9d38fc909760f847e544bb802a15942a985610ab60082054c0150b5a02b4174856503a2154c2b081cf0ab615e40549061274e415c09e871923b248c40109058815302b423c89250a3a074417b813324aa193417480ff0d5e12ec3cf870d02b6033c054869d107d1abe2f4938301e91a1e476830f10bd19f644a830f10a50cce23c80ff0d0e0ccc0ef867c8d0f074417b81430ac602b447688f50d0e217a199c1cf0ac611e433e833304ce0b2c17390628cfb074417b8143015a2254450868710a50cce23c80ad03a2495432682f70286073c09985530d5e219442d88770d820b3c19987550e9e1d2c3d786df055619f494f85ff07c20a7494590708dbf139c43846af815a1abc28084ef12b11abe0e79077015a074417b81430a2911e611a84788bcf090482a456383a2073c92a82f70d564f2a23cc4790bce08dc2b188250852260a2b1c6af08ba08dc36f81d10ac6157c4718307062224544b2887e8dbf11e420e85e68d8716e474e46af846e11e42f386798ff610a4454461f839e41140fc8fd888f311e441282370842260a23cc61f08f219ae22e85628c3f08dc3fd8421115111e611b855f0c3e11e447184270d1e235a23cc1d1004a004c23c461f83a2200c1838311101225943fb447b83a211ea2f3c97f0bce187c31cc55f11bd187e0e88307062224444b2887a8bcf207400d81cf0026179c2d280771d1d169640e85e70036004c2d280771ce9179e45285c180ca212a2d2c8a501fe006c00981df03ee07e447b807705c63aea2b3d4fb20cd157ea93855e8ac7073ca59455f83a20b9424182988ab30b840e881cf16411546493883f093a248a2a1c87b06022442292c80b10120c043fb4521a0da443c0fd8ff6889312bc3a242bd8362520a07fc0ff046208bc15e84491041142e3698538897312cc9ad44798a160414586445d8036004c03b4449880e108440842bd8172174ca85407380e61f3207fc0ff057a103e11c945e857b03fc11c87ff057a107c46242bd8376106c33588bc81ff0af407f440da28a400413c90b881ff103c07f88bb119a103442b830f08f222c422487550e9a1c2c3a18521118602b445b92a7097203ac13d845c8a4303fc45d813909de33444174479919a03fc45d840d10ae0c3c0d3840f03a211e49d187550e160a7407584b9116e02b446184ef193512e607f88bb0a0649ba23cc40f03a20b1c14d440d881e074420682c708f203fc45d82d7105d1036466840d116e194407f88bb0606232436285b9105e23040d687b30e9e1ebc27e867c881f03fc45d82bd119a103c187830310ae103445b440f91920af446685ff01fe22ec362840f10ae103445b85b90ca219e43f487570fc203fc45d81d1039e0b1c41782d1164222ca207c2bd119a17fc07f88bb081e230c29084b8881f03fc45d88c9057a23342ff86c5015a22dc328840f19d114863f487570f61142e2b285530c3112e62778c26889303fc45d9343105d10360e88964857b112446480ff11760744932840d0579112604e82bd847a03fe11a80ff0036073c009888700ee52ca0cbc2e303a2073c15f82bd0d461c0a07fc82f032e03fc17188b281ff)) (q (ReplayFast.packedGroup 6 0x7440e7807d058e2c84386407d80fa107c0e2407d838a06c407f80a50422084c0ef807d0446170405f422383621bac376872f0ea61f2c34983388427002c03c923b11ed084608582ff00fa156446f41c5802a034c0858079010a1b2c00580ff0aca154c2b0855b10160bfc401920700421fec0e281df0ab220120e2c1d1039e0714175905f07ba41620e2c1cf20920f74828415da4762292085c00b02a6074403c9265247612f2069c237010902a603280be810b02140e8807924ca20242108914810b02b42af800b015a021406988a90152011447d40a981fe074400d81cf002602a2069c0ad010a03fc0e8801b039e004c21087fb032e2014054c24103be3f0c82e820700ee3a2a042c0ff100602944718079001602b419f82c71116065c04288ce80fb002c91d8078801702a40e780d30016517c429807d2965034e005945f03a201e493280a910c608e443f885301a6209c085940910d1042e2ce806b08f5034e005807d8036004ca04807c8153517c0548239046a002c0e8807924ca034c44888951152069c3bd87550e1604dc366928d09b6226c0ae80ef1055034e054823500f20744932889106022252054c23500f2074493280d30152184ca5640d3839e0cca067c6cd25a902b607f821d047902a605489030616234a054c301060a2352042d1ff0e621cf407f888b03be02f400d801300ee20cc04282eb28a5021607f81cf03be0194744400b83a201e4932800b010a02a4488853b10f502a620e8085081e002c0e8807924ca245443f830502150216207808512561074493408583a201e4932800b0a86103c0428301015102160e8807924ca002c34385428017074403c9265015a002c04288e910be033c47686c701a61b2ca5284db09c61a2432c88f481a7107447d40cf846a107c40240858016074403c9265010a033c0698903046a08dc23c40d383a201e493280ff01a6077c44840d383a201e493280a903a201e493280ff0472202405281c4819f074403c926501fe16f42078914810b0214005945f046a0f1a042c1d1039e021482a80cf05e2002c363907b28be08e41f4841d01a621fa0e2d28f2422088a042c00b038a021407f81df0d8e214c27c94a4838b03fc0ef8235046e19e2085c55f11c5002e05688f7019e03fc0e8807924ca244410882130fe619a400d81cf002622940ef90551f8e41ec12282430482002c6978e8e801715e407f81df038a081c01791fb0e321c7400587130f8e02ac02485bf0c3a16ec8ff87330b1902b60cb80ad124e21ec085881d047225ec36281d100f2499448894a509fe2572085c0bd28bd02b6085841f015a04dc28d40ad83a201e493280ac8217065c07f810b014a117440583c784720f1a22ec0ff0216029422e851b8cfa1fda22ec6c709f2034a056c0ad1011042ea2f851b032e07440e780ff064608e41e381b5251e1d540c3810b0c4e0b12067c0cf046e033c22e88a5115208d421487fa88bb033c0e8807924ca08d422e891110f6149429dc3050c7114960e785a52089117606781d100f2499411a845d08f32454214880888bb006c009807701fe073c23c8e891cde3a940ef81f71d460b8c2af845c88f303fc0e881cf0c3e157c0cb845d03be410c120880300ca20ca22ec85f060a233a067c0cf124e103c1e3c41d1255033e06781d100f249941e3830110f6117436582390a4a104c3f7886c88bb033c1e383010b5e21ea1e3c0ff043a0f1c452861f1d4a103c9d843c79fb2073c822840f078e07ec85343c7883a22a2067c1d100f2499448880cf01fe087411e81d100f2499440486cb08261fbc48440cf83a201e493280ad847202a620e8914810b03fc0ef889480f3021403c84790152033c44a88ad112222843ce84eb015a214c04e87fb03620f7496440cf8152021403c83c70472033a1e3c47901fe087411e845d12f220941e3841f12a61dd44bf445d81fe087423c823d0aca0f140128553002612ec1ec85630606249440583c70836247448c85c707f211741b7883f23ba2484223853b1245158e1ec83c50aca00942a98013121e20241e3841b121224142e383f908ba0dbc41d91dd088e242c486853b80ca10bc77244bb839e0f74a7940a980f202a423c889501fe087425d880b047a107c49391f725a619aa25dc479112a027496984ba8153021403c847901fe0874054823d013a4b4c06788ad1122214c1ed80ac819f11e407f821d047a027496980c707ba1dfc76e40a9815208e4412945f23ee107c4bf40a980f2021411c80a90d82517c0a991f7097a0c0c34e87550e9e1bbc3d780cf0f020f749b540cf8ca20c0c36084f70ac619ea054c7fb28be47dc20f88a4810b01e423c80ff043a021406780a9112a219404e823d08ba47dc00a85650aa615842ad80210e8102a6054801508f24b4c04e80ff043a15942a985610ab608f429d845d0f3a1d062a981cf002647743a0879f03f23bf4771479fa0460f9c8054741a1220f9c83f40a981521d0444888630f3e005423c80ff043a15942a98561039e156c11e845d23ee00848398ffd03f23b4a054c1cf115a220c04e80a88f9b445c1f3912c8e831d043cfc09d0976214a3a0c47901fe087411e87410cd6214a3a0c01508ba194436085650aa615840e7855b23ee00848398ffd1da607e445087fb22d613ac3aa86df8e964ac229dd1f70041) (q (ReplayFast.packedGroup 6 0x219e1688b5890cb1c040f94863856e1aea430c46b0fe5217e3f9846f24b9149e293862d06451bae375821b18d21274635485d935227dc50d8759143d1bae37584a3093231ca42dc7312481216629d83828c5f18bc315832290af053426b4853883a214a42ac5b30d75214e20f8a2c909f473c2d5484d929e459a425c6350c761aea423ce7f20620e9c80748438bea470a420c6370c7e1aea41fc0031a020e9c6ea4821907e208476d483f90420e54893482187260eb4768401d803a208488a483b90661aac0bc48398cb620ca41bc6270c8520d62ca8cb28e8b07741f6819f078e1d12419c61310631b24342482f83e605041e3819e905b064c415c18d02e520a635586a10c85209e4138e77075a404a413c39f07423a0a412c16f02d2067a411c34f17dd208689383a71da1207e870828f1eb120768e283bc9037400c1d38e74850f0a1c803481981b600a240bc0c90186067a40ac58115c9204e4098815130e03cc4c2481581de03c44cf48139322275407689a890230ccc248477d80664e2a2bec57d00661df2407c33309152036147913e901717d413045258a4a135a404c65902a1201e13b82832161052e0a58805828e00a2074c11301d1200e396946684f732d413d8f229003128c07882d70d8e0c2ca0c43ef849e0fba3ffc6cd0a0a14da3fec0b104551fee02c8055033d1fe60c99215237e172c1ff47f78822265a110c0e70bf608822b7c56f23991fd600f81048fe71fcc3fa8fab08d23e023fac45108a63e2a3f9d4871f711f8631393d682eb069c16b81748fbf0f541e985b309a9169e31284b10c9104962d387df024a048479047df9ce6048c72945a7a92e39fa1edc3db0b4d1f761ed930e8bcf0f6c2f3453b87b614ea1c8c3db07211f561ed953a8f2b0f6c3ca44cd87b613323e6c3db26011be61ed86f880db0f6c036479f87b6523a3cec3db2a651e061ed8e328eff0f6ca1a477b87b654d22f6c3db0bd91da61ed950e8e8b0f6c8d8474187b6550a2fac3db0be91cce1ed93408e630f6c9a3471587b64c42389c3db25c91c361ed92dc8e070f6c8ea470187b6492a22ec3db08b911261ed84488ddf0f6c8f246bb87b61aea0cfc3db033d0cd60d38301066a49ba03cc1a7061654ac03c46eb951e125454646df94aa1b7c5c2849d17011b7e25194de8dbb00e469746af8da612bc3b445f38aae17cc95682c48d4f128c5fa469d8472362221ac21b15660c0c54043db8d3a27341ed84350d4e378c1f38e168d3b0f741ec83db086a1a9c6fb45e98e36474c999424d8bd20932349d4a70d1b12542518a988d0f323c645849d152d19f6534849514cd19e62f08d108cd7552c3e046658cca0b6416a8a888ccb294416b8b648cbb0bac35746398afa09e4a5e45a38c722c521edc9cd07d20f6c70b4523864e148c366865b0a7514a62e985290656168a329c50525190bb66e082ec8c73514457e461f8e2a28e41818a3a87df0b7c1f7942b05821a84381461d8daa1c0c00246099fd20a3ca2545e780724c3a2f1c6c10a0605722e0c6150c1e0c8a2dfd36f240107262f185750ce216b430487d123b21cd40e445bb8e5a0992275c4f709d62fda2d7c6250c8916a67d691a91f09169e02d90b48b4b053c332940485f7053c332935f088a0bea2c7c3d70b661a2213dd00704f63f7a2c6c0b7005115a627c8bbc8acb027c04b83328ac717bc9dd92448ac310549ce455f8afa0a141028701263d156e78683a122cd154632c86848a8f1acc35286428a8703c416b8499021e4f1c198453d80864dfa0aac5a90a7a169a016c02d02a914ee2c7950c80e701cc41e4015802a25ca0c1c0150305149600a865c829b00540a64141802a050228fc0152a39147600a95288a37005496044cf802a552225ec0151bd512ee00a934c8953005491a447b802a4af223cc01524c5117600a868c889300549114439802a484a207c01524190f1e00a91c8866700548e54029802a00a2191c0150ad1009625190d880270094009810485e31b2c2ee42ef9fb652dc73742ed87da35bc0ff8d54848b06544ad41e388be078a121c32d0fbd042e08590fe84830b845a742238bee151a015c6d5005506d60da84388427036c25440b1802a087407f80b0842312949f341c586124aca0cbd4eb2919061ea50834682c7068c4f3415d835a058a09dc20727fd042e101906a815b13fc2674085840e1b7203ec2ff28e101e60d3922e80433c4c0908fb68017005403c800b010a48ec365807d0aca154c2b0855b240e008405688a5235a12ec3e640ad80f20214365800b240e08dc11c810b00fa02b432984df083e202c3fd928f0eaa12ec36f40ad883e206a042c08502ba002c056810b00fa03fc0e881cf1152549c4718187027623ea0c3c19701590576210810b001602b403e80ff03a2073c3fd9527032e200c402813b83be179a03ec08500f9034e05791de810b0274005407d838a01f40058079083e057203ec1c501a6042c03c80850d96002c03e821311da481c492851d0276061c491841f0892249a0c3c0ff03be0844052800b00f20c8c08893530e7e061c0d9923b124d084e0e881cf0f7a01f406989230a3e084407f81c5014a042c00580790646006c009883f00ee06ac032810f04261b6c37b812f09261d142a8421383a20bbc1768ea0842320fc16381d1039e0b4c59088ec80fb) (ReplayFast.packedGroup 6 0x2c14887f305c2099c1c48583077616ec2ef901f11c24bb4842877d1e69157648185168793031c11e891b149e267c06383c905c208f499c82c7052211143f983b9092615744bf842110b9157611e891b086600e46d680b1045616ec356911d267e24f21e4c23d26720b8448d843307921434222872d04ca15742fc83d509b1293e01e83b700ee02c41a68051045524f6467893d1b55292e24a84a31575290e66b8499158128ae6229335198902b60568b249433101c6554a0d896248024f3d0271e56116c81a49d3965a126452149cd896254524d9c41d080e2f9a1a5c34b089126be5e4841d11b9267e02986dc931f07ec844493d882224f213dcb0d04f5260e66592191985260648b900292ff24cc55e497d9e4611947fd497b882e53824bcc3fb068e172c6f24977883a515a4bac14d09b11f163fb84290f8925ce35a86a90c8125c6131940f0f0125be28a87b491c7037c4714861890e11fc1dc485f807205940b587dc8fe7217c3f9846d10c125b617386d312cf189c320496394960b24527496185b22bb2499c9332785257e4ec8987093a275a1a5c1e706951e26951855d0f11223607180df111a097a4aec5b107ad256e16c82d5059629ba4acc6c90c85255e54b8bdd01da2c2a45dc41f1991215636788ba8b6316c442a495593662d2c2148b4892a703b40964951897a0d1a2d9c5b10b662102221c4c1088523de47b8421080e274a47bc9db08122fa21e7c3cf083e10744e1435186a216862b985a091e32fe42028be88ccb23c433288f7179925363a08864928f002c22449458c2211223fbc9990fee263a353c4990d4d250e9e886d30b5624b43a082e6927f0b5416c821a927b10a4506479da5321e7249cd24f23da46f49ad493585b60b3c53d43d3a8720f541e98661109516ee1ea83d30aba16ea433c867114112ee31384ba8c8b170432249339266539455f493389322862498d1651f5e11bc8ce492fa4f620ca496c6ab0d4219022fec6b30d5a17f425e492b88a246422c5c58b11be302c169821a924f0c3c616492595e22ca41818afe8ac32c7c4d7841316690fc69cf8a2b273e15841f84923897a0ffa490c6ad07fd247e0d180ef0a02071248ec6670e01246e008924c922f245c14482711ea5245e85d82771ef1072613a81c8804b06bc01245fb8caa2c6a0edc1a303b517ce2fd85f2922b17c42dd46538d9a194a30ec2e30c39244e01b934e915717e44554911898215341eb801f0a9e111a487c00b06451c060ee8700921b165435d490b85b654b2484c3111901197e0a1865e920b06b468441db821e076a318c631271112eea0184ba920705bc0b485e691af235c27e8b3692034d1446b8b2491ff0a241458f6a91fb02ec0cf48fb87ce0f6487c48f3828e0bf2477c8ef1eb6113c87348e591e6239247cd16707d2458a477c44b08ca3d82476c8ed11de0c341878ae08d1b0a2c13a8fe48943128434648f785b6298a47ac2c128060f1a430c45510c24582479c3e507d243ba478c665168523be5ea8311160523b659b8c7b06162fea475cc6f06222bfa28dd4030a3523a69bc82c905ae29c2473d0df07ce4342472d10b07ce43aa471c0e3033d231616d861f1189162e2c58a5291c32dec2028b8491bf0b6c1678a7291b71b4432148d991b62362450c8a11525231616d88c5150d219e4338a5a91bb237446f8bd5060a30ca46fcdef06162f1a46ecb031bde2bda46dd479061e0c045b148d995a653f456448d789fe140c66548d584aa0bda469c25724a923467278f751ffe09dc85b48cf999631141818c6a919b1a2c2a8850e820f041c5df407d80fa259a0bfc17f1db1232e199848c91930c04620485fa4ba217c93587f2918f2b6c5e6830f17c505fe8a0900102fe4492462c30110f1230e3128ab48a4f149c35d48c18b92539a45fc7fb03e117be2f7829c917b0f7477148bb8cb21aea3f8c0fb01fa00a21e5d4d907961fc245cced7075a44f245bc8b71172400c1018eda917308141048e74916f43747f682071d7522d6237845b223107f61f688b503fa07dc67c48b587da33fc0fc8d5491673fc488182071d8922c69ca91fa90df170c2e285c10a8d1ef60ee81ef0e030fb438045bf8a7621ba2a1c5bf0f79096e0d6854284af095c12d82e6915f053426948ada0023b641039140899b4d44566414182821332455c2f501c60992454d0d31d763fb404290dc914f0bf40a3880b24a922961da834a914729445bc8b5116862dd45b9810d280d22865b782d31821227e7639109040e3fca44eca5716d60b445aa489b8dde040244cc4f509e62b4a039c89916aa2e145c78b8b00e62d7a44ccbbd080a2d9a44bc895170a13fc567489589f213c4566479d8f3a54f4191462d8c5a1662449d0651fde07ec876489183fe08147e4488f83ee428a446c327033d222e00580150d091b2e36585dd0d5a2d72444c6a90d72177226ec4dd1665221e44383ad074243b2336c6a30cd9221e75e839f1d91221637793fc9107534473d48819dda3c6c22b8f0490ff118c84a487d8a1e154428b487ba062082473f48798c3e291a43bc5ed0bea0a72317c62f05890f7e1ef91828c8b1acc35286448ab7156c1d5839d1dd921d628e864090e71dec9204871a7b62b5c55847e18daa1f82437c3db070921b63fd81ec8f571eac130486b8aae4902434c6c90e81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16325e3d38f0a812bbe17f8aee977f238c37c4bbb8d4a1662208c411134d18b61bc862c976f52cc5aa8b3e8a4f149c2464abb84462aec2df84c50f3d2ed65f089d108522f7a475c22d05cd0e767f38fc3040239c20b6c8eb07560e741d48eea82cf05b40b3819e97172f8421089d08feb003c3fa4b819d2207ec7754b7d93ee26a418089ea81ef145439680f685570c0c1554b7b8efa42046c884568bf317e499f42f5833e0bd44454b17964e26a420a8b1696cf0f1c1624b2b8cb22caa5b1cb27084e26a25acca0b0842329248ec91d03e12d56138828b1d72081c8664b5397122b341888b4496a31dec923472b9e023acc76c8ea90e563be20f1c4ff09fa2b4a0dec1bd03c52786538806513c123264648c5c95f72c0c11e44e197e213845f5492b89be2faa27bd50918de0bfc624446989ee2fc20dec1bd125611a457d492b837a24ac8b4479d845608f21ddc79d07760c3417f8c4c899b13345c240ad95f202b23f9ca9716e60194501479d8fe62f52247c1dd238a0fb424786a30f392d3e3969467169d078e61b81e322da112c8ca4b4fa4aa0bdc2fb93ba9663139427f8b30966f051426944e7966e139c59848ab9abe22aa3f5c65b0fa91ca627884e517ed1a36346946689d713ac394468d8e5a1faa206c68d081922ae0f7886d11561c02048c0e501212cfe743903f04023f5a59cce8704ea39c2599c63d0eb92cbe797828d207d2cb639685149643487c12b4b1d85ca095a346c68d207609c48654b1b96362c7413a8b38963b43241389034963744fc85b82791ffd26b62b089ad082a2c72293c6ab0d661ad4293488d911a0982586d339238a24e2581c939238a2eb257dc45322b1200e401939a8bdf519c2f7844695ef0d34405827a94d310a424a84a31325257e411893312be1a9c2148a6892d709ec26ec4dd12d52bb61b68daa901307bc380865b03ba0fb40f781ed10da1c0400b8019101108261018209206d2b9659f8ac506022d0222bd19724d23e9c22b8f8695833bd48bd9151073645c255ec3e707ba445a55dc193033a16fa546c501159d238647090da924b103c3424873864e21cc68c486f89ea2ef2386c70d1249214631293b4908b12cc1e14769908a2a3436b8961095e1da425986d7001608dc43786648ed30e24a8187ef11121da47254845951a1b5c30f808d10b9012e025884510a12a3e1f38f7a9287188c4a148e9a6f223a454482cd18112a367e986d104721fbc34a4a7b8da2002c306861108f21772437c86f0bb929be1b88379096919ce88691130ce6442a533ca6705b60b4c5ff4a6794fa0b3c5364a61938a26dc18189b494bf002c437877294b733dc0014a559cc611bc78748c782e24ada205c40b118d012e876804b1d79294620d8417138123e647c83e507ce46620d4c1b303522612527c19300bd28368768ebd040e3fba4ddc23126dd24de04f80970a3524d63bf80a091f72c8443c48e1a1a20fac86f48d38536377414f48a181f61172349c05d0a351a1e349868690f3234c4708d868d2b26ec49b89c08827104c5f6461f91f6439487742dd8c3e21e45498301150d054600c815083b30b7434a81d890cf228449a886693df1c0445f4593aa82164a4cfc6d7255525fe3b190d092c72d4c5b482c9168925862bb87728b274edc1bf91a70b260b0a49cc5d31271256e4dc841f16e9250e312838491d723ac785839f1dcd23ae1d683a122c922ce459887b90f60814475493d9cfe0e6c80c4939817208aa492c6630645054600b81510ff5240e00695588ddf064c115460b91c60992302c101018603243774497892e2aba2a0c60b0a821812475c2031e1523864b0896291a7256c4698a61059e297a469c2db05a62ed2467c8cf11a60b2c16c8a70891347bc8e28489091616549cc48d394a20b345a848cf976e298c1698b42903f207c7f6488b91c6098a26ec421083a27620d0c1a109e613723f9cbc706062fea011c02311d62f42205c40b18ba0c4457e45f3a67208f212bc257018e1ae4354832b0bba08f22d4c39f1ba90d2e313834a88c346a42d48461196116a68d48cbd0b5116ee7c18fa308a23eb21a5c4a9069503de49c892501ee31ba12bc2570a93031c03f440b861a0c2c58a43c9969610745a443bb98660c1c63d438b8e5a144212bc257133e18f41dc85810a91095e16380c7001610cc1dd82e704ae1b441c595030bba1fbc9558493076e12cc99e847900720f1c92d88d30be6217401c8c030866028448187f3223a233c497841f11c1095e1dd82570966250a12bc0c7047a25fc4cf83b9018e267c11e933908660f241dd80c718060edc99e863f133e08f499c82e7141a189c48d8433001600e46d68077016216ec993840b0aae11142fc82571116028448187f3127a44724bfc91b149d1ff601c8dad0ff924ee210946c87770eec06384330016267c258862514424fc4a8a803d10c124e69d48924925f24bc20f840513e924be49d89fa91c310145de84f71429217e517830313dd21762ee87ef28711df6a5f94b086db101c1b645df889a119c79445bb895208aa1ddc0c705c2246ca1083bb096653fc0c681890da6246c9e8892d05fa1be449c829c8777031c1dd829d10be493a1e4c3d50a9a16cc2a443bb85c2031c48d892f07920eec2aec3b70dcd0eee1e48445018e157436887ef05c208c49ba891b0866) (ReplayFast.packedGroup 6 0x518491d809d175a4b142a691070d96302c1d883f910a5302e4948dd8836b06d419c482b9056482a494c6a31251258e6058962975b027c8ee40bf836202fa15ac2b510d922fe17886b90b9252542e2823902de05a445f85e70ed10c664d98bac83c30c6401981e123f52f2ea9b8bcb1f0a0f8c7bf4c819e9a0f847a54a8594e2067a4bdceb71d5a19c475c488da9ea53dc4bd4245848a2232227c44f08ca2a12227d00d089e3c9233cc3490cf106166408184992b04e4910494583ba0fb40e78944991b05c44424c8b847201fa642c2db06712f26087849f29a9074e17181d2830b12b41b7818517920ffa640c36f0d4a1acc25693ae98f732845de8c5a98e70b8c12b4c7184721a6416d8c6698d308d412b48118c4a204244cc5eb0479133644c84cc98cb141c9ab4071805e01c226bc18909ad0ade15b81ee98c708049f94399872e0e647414c4f87c6454a3f5c6c928c21fac4184c1784722a7420e8a9a8a47148c60b4c4da8124b12625cc4b204a0a347934c4b85160a247d047ab8a96153c3d54c498cde324a60bc383095a0e1a08ece8302423cba02dc05b02390e661cc901a94e311fc42d4111982e2a640888a70988b138474c48ef995a101466441d591de0752620c65b0d0b1b343424c378b562ad430c4bff8a760e12577c3a507463a0a563cac717fe0c2c5774c338016160c4924c31840a080c7754c2f8b4622da605cda505aa0b2c6054c238cb620c2304cf3d21261164843453f8a7e47f213bc48507ce1824867904104ee3efa60ece69040e3cc2608c58106b926b687583651ec9227e4d6889e90c7089c4314c0da8922cd2604cb13083a2c425ffd45915f90e861d08eb5073e3aba1d0c3ad074242fa1efc3eb07bd2fe68b783ad1dd92fde0fb9086850b012c80482851581250648b894113012fd673b83af202526ce388822b127251024bdcbf529e923c64d988f089cf42b489d90c7233240bc8c685ad09cd24f64bd94f0872f24f41d783971cf12fd681b81f721392fa61f68d6b03f638e2527c9c30b72271226cc4d9149e25d25f3c181017d22f645e8eec97cb0f844414bcb87d60f847cd480b835a06c44c847df9796202a269c7df09a5104e5f2841313a911a613d8468847740ac11d8e7c96a31ed45a84be3801a00642b04bd99c4628ea546c45521cd226644c8a8d1729071628181c4979b1724a604bbb87620fea542c44b1e5113de3518bba87770eec27b44ed9896126454241a189da0682486c1b1252202fa402c2f702ae2012480c1ef29ce199c48648d792024d1446b446988d22fb427e8bfa88d313c423448c78fce231a580ce5b1ef2081c79149a185ba01944d04109a006042489a4aa1a27e44c422d8f7494ef1b4c259864893e329dc60649ad84123c441028e80925712cc9ae490b899e214a483c371124523fe1de936f0ed1233e14084dc91472c041828c3087770eec251824289d72a8455884151321138627584e090ab010ca644197a9d6065a276c4f909d91dc606c877088c3124c23044bb85c212ea05bc0b7261118b62e7862c90a31b4c4284819864a21520e8c1d1103120be46788a28e8b073c4174739834e242a32ec1cf0e89163e046858e89cf09c432e41a18e72068427344e189c22fb2292c5250a9e491a2b0c373179910462b089ad0852158420889ac87e33f4c1f8481f883e51a2394c4570efa081c78341a9835e06a212fc26104be038c91c43698d9a14141b4462b8e5224ac5f6445d8aae18aca05428783ba0fb422e4281903e241c14082871e450a06140827f1e65207e40f88ff1ff20a34790497f92fe3fb2483c28304fa0a147be48f384c223cc12f480d901a241c9fb8f2a89db140c276475f8ebe52ca4d8c4b3144d2686a3b89a113e20c044d848b997b222e25dbc3f907f61a945db45df8bbe40b42278f3297b30ea41d58eda97ab3ddc800828f22892f4e1b885cf07f12ed699f9410901b3dd44068ffe93b327645da4bc58966344c8ef493ba3c24dbc49d4adf889e119c89c41419de605023d0cbc515be2f4a292c7a1028a1492509c4190806106c509458d8b1a107420f8a30979b02cc1ff49d993b2276c2128bf893b3109c21189d897970c9c12e4481890251544654bc9831a47aa5e0c6cd25191cde39b807c976f063429c436d86da28742048cac89db13b466e482b87fe1fe44154899913213320a0d1b70842107450340fd81fa0502587cb0f191a13b45854b0f89ca13fc5874b55852210fa5a8c4b312d900c601880351ca52ce62228b5105392cc60b38902832f065c20e949c95ff025c04f8028914307741f688a095f30abc67e4737807e46ac39b80d905ed2b1e5e08bcd06022b6a056caf9166202b2553c2ff158d2a1e5e88c2f060a2bfa49dc3fb07f202dca604525a48e1e842ab852491fb11f422242b58ff60ad447e485390a624ea493c7f5020a0f1c06d82c487af1cb40ab83d685eb4dbc162424585620acc17a8245033d23269b688c928ba2c52464c311060a31022d1c5a31192249c17483090b4528be62d8ca5061e2c4a516cf1903f2428a4b4c20703f63a7a3afcbb716aa09d459c8fc304023f9a121c96905fe0c34543410783f6395203ec1070ebe090c03e4a11a8862f5a083c243020e1d7a3fbc7f7154e105455f493b927628442038a2c92ef25dc552458d945e108466f40b38166)) (q (ReplayFast.packedGroup 6 0x12c41e047778da24aaa2b7c0b307f5011e2f88790805b011c2b7802c8ec3095c19d87dc805b0ebc016456f8f7e15ba3a2c23914b110ae23e842a8adf08042b74443a8c20bc2215c443003e10aa38ec065153516de2db85408e1b22d489146e3937210245b846b9aa722692195d04f075a0caa302cf4707c23d122ebc1972476524a2c6cc1b07de30fa2bac40f0d1112de48891dd001e00443c442158af247ea047c08f01660f520a8c3dd12964b144a583e9230a05449d3918b0aea12dc7ce821502a644ac146867123ea40840198a4d23f645fc38e87c70c0a460404e86b90b1a175c12485ad21551ae608192fa8cbb05bc5388824896f002c02081710a2e145432e84b71c3519760b880411c2214c4080889b0186363a25bd3552976240c3508974842b08543029180842b252c1f49185274e462c0a880411c220d6c8fa85170a2a40842568531096e08548bf84c510b649040cc88171b1d085610a80d08c0b0f74810803307ba252c9d3918b051e119c9d3918b0aea47ec38f87930a8219c4895415187ba0fa48c2894b0d7218147ce8095013a02f49d3918b0aea010470892c5235a40841c480c70a960a3c2f28efb0e3e44aca4d8793211e1b948bf822f0192030c0f8865d169e13140a84605813a010470886048d730f744a593a728c20bc465493a7231601047088d8f014236bc4298ce50d9a1e541b6917f08b604047ce42138426210a35ac00b14b503de1a480f68ac313a464a431981720c6200dc01b0ac107d627981f485671acc159468380aa1b8a0a3c14711a9120e1338af686970ca41a5448189061202247c1cf091d004e00989268cd7002c3864327864e229a2ddc32d11891586006856087af479c1eb45a9801624922d0c4610b7515fe0c989788abb10842048c8689ab1b4c0df947485f7141c17d41f5835e128c0fa447791de107450c4405981a10742028b1e834f068c0d281a713150e4e1c990f5072a3b221c9c393075a3afa236c4531cc11156814846d1e661154816446d88a611b4794440188022dbc5a6830b15a50f46a0e8a4882eb06b418594e902e90cae733839f1cb90bb6172823c85372a6c4c68429153906765fb90128337173c0698bd300fd06567df819d033606549868e6a83373ef40ca8e6b1e6600f414d83b3076e031c7ca8fb300163efc2ec83dd1f42023430383e91f72066c99c91dd0a9624449568fab101e3d0423b81fb1719066e42980c1242d06560ca819b1f7906567de82ed1f2a0cac0208d4b1f7e3ccc0ca859700ba0f741f48fa11f720234303816f26de08943a2432b845e3ccc9b7819485370cac14d8e6b1e6606547de432b853639ac2eb89bb1f2a0bb679981d71f790a6e176832b00a63e542ae829a865708e41958f95053600f403b432b847200e496b83b3033a3efa176d30d1f1608e41a9829b0eee3e5214dcf331f1600dc7de85730bae0a6c2d0945a85373ccc7de82051ed6073611b8256833b0f9c7c5419b8bb23efa0cacf41040216247df866b0549063e0ee83ed1a52015402c882480af1c4449c8057136503de0e69236810f05c43454073a5c25254224400380e64e94039800311120bb407b8171032a021a07bc3250656222411e819b05da1ac43428073000615fc01b86a9031e0c9401f80bd018e515429c808104ce47ec3908761033a244c07b85a8833b000c1f683d107ce22020cdc2ed033605c4354887c83370654039800311120bb4043c6b1064e1aa419293ad013a1a0c46c8086832b01cc44483ed275a031c9d281f91a3e0fa468b407391120cac192823d12e6124c41f82ed03361ac419386b9033a1aa40ca83290d6a0c9401f809d28aa520404092c510fa0a6c1d884d5058e12441ff80ad17d201ca4b9c2ed12e520fe354818f23d61bc625992c485db288c64792db0d6a05e413382ed017a0fb41938325013a236406392871aae20fc68086f12935323e04e8080990b493c638c0c702d605942f3c5e714471aa435c85dd275919ce33990e121b619bc86f444f889e288a5a0c44f050609ac7a5844b1e9d224626d8c2717211b86448889280df1b847398ff51fde01bc7e246e1848e1d8c75e86e120c917d600588e304c609140a592d081fb03f444d42458bea091255ac3b7109d296e0a59238945728ac9f68ac4945703b4a0d457189fa15c24acc5030ae1094e129845c914b31c46d147df8d5a229491942b78d561a8c38082b685671a8c15987de841f01ac0d686c50b3a083c64248db8c26226636488cc8bd348cc2bb894c8737280c20f8c8e83af15cc10381d7073617a2038c573040e0e6c02480708dd70b8400243a58cda236a1d1c3a51e323bbc1d18f0e874b1bac1d283a723391bae8b883af22d110062008311061e2d02200cac5061a2b2219fc33f117e226465488e50c3e142433f9107242e172c52d8390867f226419f8ca9086d0cfe461809f013a22fc44c833f1952002c91d8ab50d461acc970920709b605a40b895070dd6100430886230e1a19b430f8933078a1b140da87550e96107451548bf9252256244cc89910760cfc43c489980161b2431386430c2232bc2078cab03ce32a404e88bf113132be36486270c86183430883291076002c35d84a919564b8c657800517320064a604caf8572027c04b88f49957189c49b448d891a002c2b24ca9995216045d64ca9a20a) (ReplayFast.packedGroup 6 0x24ec26384c910c900b6100802c8d271c04314467d802e1a4a152ca2b14660a9452945b7877e160444942498ce216dc124463183ca12ea315c63d0465165632188290c4e1ef22c7cbe5297115f637c829c87c73a74a598e9907c6312a277cb6705cd139e5778bf489533cac2379034891b0e0ca198119122111e66408f54879b00bca3d40d1806615f439086f30e321c5c14783cd01a213bc8f9428781b60a1ca4043ed8c221834254886887bf124c9aa43a995ca0ea4564830516b50ea61858aa686fb03b4185815481c708d414982e705620df407187ba86fb0a4c31e86c91732196c3449355176901be7e9806e869f0aec2ca81f300321be2162c00b08f107a6353867c81ff087407f84a881774b8c19f80bb0c7a18d436492070016183430886132476027404f809714f607a49e682c5119647149c993851356234448d83cb12a907a653d809d001648ec0f4890b0fa907a636492072a0e32a430986110ada025c31a885914f602ec31e800b0cfe103c0f483a9008a4e4c1ef84e683d31ab404b809f013a002c11681e905ce00a40f3922d01b620b43ce40bb8c6a1b24903800b0c22184c91d80bb0dbe0df433f840f069e08b412b82e703ce32a404f80130b1e18aa1a7c37d0cfe1b2490380bb2a0e18f431a86130752481c91d8237195208d404b893310b2447480f83ed08c22f2c144834e87db300c1e1816d0d0d0ea604e8a7b04790df6005860d0c221f5426784a908f20df404e823c86fb48ec11a8852817718f431a86c9240e002c30686110c260b1417383ed06fa133c25493cd22020ddc11a809701761adc246437d8c7a183436492070c6a4f34309861100160b14173844906f20df411a822d012e02ec1d442c5a79a046c31891ef0952519c35d88490589000600086e88db7000436d4925899e1f521cdc39b082e106c50d462ba9663a643158bcb0512407a489c24504f524464128d288edb1db46a345af895e1b4c2d74901853a0a7c170860a87bf0f7c627916691df001443c449b894e126c55648e38e66216a46cc239181e08e416d82cf14f123560aa8adf154111066d98440918b4b1472548c1951605441f382071179201e356879923bd09ae0ea844f168209ac4038f5087030f6c1c048b58eae45aa2ccc599138e10842048bab0f922e92449c6b1077d166611c8599112608bc52e8bab035a0b6c67d87510df622d45cf842317922ea43e18ba6916b08bca048ba9047210745d5435f955e0d7c5924893845e2cea3dcc7b914e60b2453247b985ae0b445dc46e18f7e1f7232ec06b05b2254a2ccc235045e2e722bac5d903ad148697085990ae90bce3dc82f3026e2c8a236cf15032a11b4732443381da05520cec19d11250ed605b83b50866555c0cec6e1033910ce1da80b72aae224a1dac0b7076a0f9c29043b587ce0ed40fb820521410ed681e81ff1fa902de12b833b18d201fc21983b5046e00e42f3807728de05a43fc87b5016e214a001c0030cb91d8600187608beb000c2fa460b8006182a07ec00301f9226e001889a80e7000c03948a78006323215ac003056917a600185e88fd7000c3f548a580062ffa122c00304892216001888490c7000c431488b80062402444c003126922060018aba90fb000c598487780062ce20b3c00302cd120e001848290db000c5df482580062092432c00313dd216e001888a90b3000c4ae484b8006238a2d9c0030b65210e001885a9083000c4b845b1800616c241fc003128d0f4e00183d2902f000c4a6480f800621da2dfc0030b7d1fee00188588fbb000c43247d58006212a3e6c00310811f1e001886c8f7f000c3fd47bb8006205a1edc00307b514ee001853a8723000c1c847b780061f523cac0030f291e7e00187cc8df3000c37c478180061e7a3bfc0030f011dee001877e8bdb000c2f6476b800638aa398c0030e611c5600187148e07000c38144498006112235dc0030d75067e001819e8e37089ca6944978d0e125c252849f197d125e24b8ab68e13000c5424707800605943f8816b07b51ac61e08358823f16840ea811f1e111aa6001940f0ef51a7618281548c8b482431e868a84bf097c93245cd847222922cfc5cd0c890e861d0827584e609d40ca45878d3a065a231c43328dd10e698390050ec644821d4c0030372027c21c42598022096447a434588c611940ca41559ef20d145808f7b0bb2396c1d68f23005e2f0c38d91d302a90d165478f6d007a1dac5478f6d007a37347ba83a91ef6176479185791ede161c2cf8587068a3dec5478f6d0f6e3d0c68883dd07d23dc47bb93a7096e3dcc0ca464784fa09a413f8f1e82c308e4a1e832d02c21064a04840a82c310744764129834a058438387090df61bb45f381288b1331bc2dc8c6c8a33174c11e4401a93e52aa1f6c1b905cd0ca6323832594660a960798a4883fb00bc0fc83af06a1000e0fe800281071464713400380060d6c04141fd8082020a001c08300061f7467c83ed1ade16241008d730bb20a943dd8d571aa21f1c2d68249274e35da001c1fd04ce222400183890fba34941f693ad017a364472394991a3507f644483250f7e07f2192c0830d621aa45ae41fd91120ca4192938103fa4eb443c809d080236d23eec8890f7f031c9d641a7834e51ac5ec40838006020a380c67f0d021c0222ec1cf08f2172422e88c08f13))) (q (q (ReplayFast.packedGroup 6 0x2b606385e681130e24462408588361064518405f89ae4b3a014cc51081227ca011c023140a282c5d889a4804710245848c8317623222001cdb1004602240689555258a000c013802903323184945854b0a9a441c1fd932501b203a43bb951310a500a6056802700060104068800b0046473c6d891ad010a153488380e50ef604fc014856f00be02c407480d98f6a0362074c23d26260362072c18d03760fec06cc0d90d2902b600180d10112008c02091cf1b6246b4042854b0a9a1a0c88383fb015a06ec0b594c703de1ddc42940ad833e1ccc0b280ac81a3027401140ad86260a72044c041239e0e940058041235a1534aab8003220e36c48e7808500460a7c07d856f02d6009c2a7808910a614e435186a11139023e12e85f904c1022606380030046024c0648239001601046d891cf010a0a7c0b287f10f7e31347e983cf030e368a011c041011e028401183b723f1008e0448041239e008a044c089011f031c378808e8113010430380a101124b148d69557239e2eec2a78027015a12cc06840d98f963a72068c853046e070a056c0a10112022c444889b01d20bf48dd95030a72214a047c0031b62061c90b80c9018608e401384050d3202b4442847701de3edc1ee8f9a810b009c00192c5008236c48d6854b0a9a153c8838023010a05ac04791db04de1e7c06186830ebe2d44081408f810e124c047816b26262edc3cf80c311ed023e0478239030e23c2047d25309ba540c5f9933f1766023a042c003258a36c404287890881021600191ad0a9a441c9628027004620b45dd868b18c2153c6d88493010a034439988e30de223c411c808f89c223c4047872a81a31a2c06481bb09c223c4209950308da4cfc047c103041205244564085905a3184140827b11c603240dd88532a064cfc69683e30205008e04080270006039402091ad0a9a441c2a792c51b62008c22a846d011e12cc22a802f0d1646b42a691070ad606848fd87190eca034406c808502aa116c89940d9a30e45e418b91a0810b19c45fd83dd02a2107c042917481a3468c1ee9188811f0364144828f011e2c62011c68b02fe0a0413d81d100462f541f480d083a31ed419d833d03a208e40c3847683a334a405080890be905fe56e8bf117d62ec45e887b5046a08dc41140e5a35a153c220844708fe363c07287ba804f000c96280270966143a0a6c26712260a0206cc19502aa03640a885d907ba3c9c72f81d71f1903667cf8f311f7639a47c9828b0eda0c5a047c3dd225d009e9628003096632a42864003804e027404780270a12141c0b891ad0aa6152c02091cf09b636c4249872d000603640a681030d0652cc7e982c70291053642983f90ade1ab41a180e704f60a7426e4149846e2fcc4978bbd10be102465d83031885040e34a8bf3079d0366020808f00060224013850702e246b42a691cf0f320f541fa80d90f921f3446740d98f9a0a7a001c0d9000503a614f829d10960ac413240d981b246b42a68db1011a0f5485285f281b3023c013882500821cb4283816f02e246b42a9854d23ea473c6d88003011a0f541e3823707fe182c9ec896a8007023c8fa80270006141c9628bbb0ff20d0a013c08f235a154c8fa8041239e4b1406c8d290142181c0a6808901d21c24259802681d314c428b9461125220640e140d98082023c06c91ad0aa615342a591f5239e36c405e8239018603240748103032215fc6f284c50996053c117823509b207bc2ea94c710b609ec3e682c104c624a403e88a88207023c02091cf235a152c06c80e90192154c08187bf08f5040e04791f50f76010406c91ad0aa6473c06480c3012a08d439683c70c16040a074c0c9018600643988149109603a421f823503e6040e13d829d05ce0f447e983a881b304043b88e2d01ae1eea047c0410206023c059c10101ae03643dd8d8e811f040c94585530a9e15342a58db1258a4a1c020814502d605fc04b81d1248e037438484ad0166023c41541f195ea2e5427e8b8483a305148da84d30d421ab4a81933925262f8c0e887f103e213743af83ce82ff051406180c901261c248da892109a5040e962872d0206030c064809d012a08d40208db1235a473c2a6854f0d1614640bf85390d421a9426883ff07a905fe480807d10b611a40bf45198a9e1e24421410380164b140208db10a3234740818d291b1e22bc42b85f72a0649042568852820736c428c8d1d020620ae95287f9aa06214a28ccdb1011a181c3fc882d02e606e4944854d07aa20ac852851881a3452c80291471dba081c068490b851a3cc2068d14301a20552477d36f1d31222e144828b03291f2e1f48e988d9729444ad426384c623ba1e8c15529660f42068d00501a244da2bac7c7028a222a1d8c6cb1eb63da41d893a70aea0652365c3e71ed115d62ff8f671eb20a0414f867117e21b2c2ec8bee87630ec43e593a703290ec63e583b11ec20fa47b284b707ba3d7a1d8cf21258a11347b183b707623d9c72c85751eb91f2e1f38f5a8d6f18040ca413182620a7234dc49910790ab60ef87cb0d360ab2353c6a70d6e28f2469c22f0c0d227699f88d3126e027c45091cf053d21a64f8889c90cb043c9e947178cfe1a0435d46f9a0de4442374c1ff1fad1ade07780f314c5112e22592491dca119477f46a781de03c456d444b9cba398c2258e608993) (ReplayFast.packedGroup 6 0x32a1cac32d0e8a0b1c16b93911696189c3e78b97072a13cc5c343958a564e1c19680cb24ae0b5c9c8830316960e945b0412b821e06b4077817b02562e5c37b85050f0e1e5c0498b9086530ca4163940917262e1c9c3886f070f0274568432986522e343e1893c86530b1c3a2810f070e0ca43a8878d0df60e541d48b77093e389c95d8b5705c22d2c0788b8687530b1c1d48744872b0b1c3a2839516ee0ea6a048b93093a03f45de4395858e0e1c3a886fb0e8a06b424f839525510e1e3a2810f06521e143c681ad067236f434886c117262e5ca04923b16ee2e1c56884a501fa0d5407784cb08e62e442ff836886531d140d687570dfe0ce46de86c117262e5ca04923b16ee2e1c56884a527910c96006801703ca146a18bc3891c9601fc15bc0c71c950aae1558425084e2afa155c9990846265a0f8cc0514da127460341e39ca611bc74341bd94560c920dcc0db266d06de32882aa833f28b459f417394560ca2082cabd225a0f6489040fd81fa041491d84db033e2e1426f81731705067e07e81052476136c27884e5171e05ce32c833f220a52543ea410581fa136c08281f102e613f44e284b908362de20ccc4b30a6905ce07e81f1020a136c0dd853509662dcc4de9313084e2e1a0b2d22b037205140098172820b07c407e81b709b6142a07ec0fd03c62b342818b8881fb225407e84ff170a136c366928d01fa13fc08289bd08362dca082c4db096611d207ec89509b62b3ca898acb0d9a4a3420d899c81630cf412b40938ac21a5c265405b8a064eac18792f28027024c551816502d600fc32580132a4e187436a937f0f3e04146b080ad142e016c05d86290c6a07cc05883c302da1a1c1e5882e816330442c085b707ea0e1a02dc16b007e004ca93879f0daa030c049937f020a285c0b280ad0c9618740588aa302e2021c49686e1236a139c36f8b1b12a9004e009803f0c96024c005816502d6067c2a585550c4621d415b805b0ef603f4383859709dd03f62ab92470a9605ac0b280ad1546002c0b883c109ee1ac40b687bf037a1a1c3f88b1b17b9016e0cc80d70f3e0b8407e805b0f7e13da15bc00b0aca002c0b5803f056d067e049800b02d600fc0cf8565056f54543bd87830e0e4dfa0cfc09d016208f40498013069a05ac0b280ad01622a8c0cf80b9243a0f048a7419f833e4c943ce401382d600fc14b80bb0c5218d43cf82e70d06004a058c03f02d602c43cf8105056e1dca058c093052e1b9a049c0b1012608e4005817102ca05ac04b80030e2a0c5c38393131b410c5e049816b007e1e7c08282b70c7e1772049c31701860c5c0058093018e05c4001863f016205ac01f83d10e0e14e46d043178c7e05c40b5853902ca05ac38a863d0006160c04b80870c7e00fc32580b1001605c425a840d0e0e0f6c9bf879f062e513c26983a90f9a0bdc333431780160dc41f985fd017219ac2848316881b02c425a816502d61c541e4c00307790c5e48e84e703e210341e440b1895e12c404e8141007e025c00580b110221c1c082863f0aca05ac0b2819f056e1772058c00b012e159404e816b02ca067c01f80dd26fe02c4257863f05da217423f847d139a0c5a287cf350512422a286c7c7028615d2284c525166d139e3af8c44803b0074804827d0095138633d88b50fd109b6182826c89971264432434f8d460d3a243c6230c910f3620d855c841f0b6c10742598a96132a070c0e1090d00de006867c803f00dc1e6401b803e096200cc01900350ade11c82b681fb03f43cf448392ce120a1ddc267077513661038c6282eb0b5c0ba44d7858e23ea1ccc4930731134600588048997155c4834085810a2d62262c4e7108d07fe0ff81f708de06720d0c1a1111907fe37c84c5040a1ba20fbc3b103ee08140ff8f1c83ef3cbc0fb8f3c88a3132c7da8f8708a23e9a265d15d08d63152264c60b05390e6e1cd809d0991121e243886b2a2d13261cd82390a5613e420b8c08873714ac278839a898b223c81f41b58d8e49843d687570a5606d2256ca591386019c5bb416381b255145a141198f620c3c9788162822b02bc94d8115023211ea255c7031a5d11b604f88a102d61e7a234c143049e0bda22ac0ff2981111e2c38347028111062098762886f031c2314413819611941d84411850609f454743ff93c6108c4f243f98da620da1fbc84d129e3e24233917287eb0fdc00585ed089218621f1c45f18910f5605d876e87a302040db879e876f16042f882c4876753042ee43a9870612c41c343a58c4e48cca1543658dde0bf21a1c6270a350c5e0a08bf31b110ade2e485c727c50ac636084ab184d071635e85b9038909b609b932884cb0adc49d84c910b101de9b794e707fd0146132930d076e09b458e8c730766031c01e807712361d8412b8c03009e014419e89cd062e08dc0aa887105621b7ca79895f0bb2120ca268980862f050c12e823705621b7c49994f312be17644a042b1a0ea0f3a137c03d1a5d09b63ae825684cb4c3401e8ab4827f1044077813e84c70554857828304da3f7a016c3af0059082604083b103af1a9c4ab41d18102387c1d8417f900e16fa0a4c6a30d561acc99f877e819710dc06591ac827f1f143fb4103935a0d9454640fb82a23eea018c037006100d601a803324ed03a69ed80e58102055206cd53f2a8d034606d8291266d)) (q (ReplayFast.packedGroup 6 0x16f4a9740a582aa043405281270dee1cbc39d82ad025d02964d4831113a9028e1718aeb184209145dc402b8382000491d802b010248ac1718dbf0146108440940a382aa10844d489d5060a097c4f5400181521b54049800101462fbc06980a7001624fc05f80e9199a154406786590faa133c5764001814e2c9c66381390152028c5f7809301a628740d28ab110e224fc05f806505c6307c08683210002029409740e981462fbc0538b27062203a4558412f845a1662051c0a3025e3322051c09301a62ac40518ca718d905d625a80ca815302a463640a781a62874053812f13623322097c0d3083e2872054c0a901a702740ba80d3025d045637e8cd281a72c9c0698181199224cc2b440d3964e060466484f9167a0604069800b022a11da0c0d40901a732440698ccd02ea08d463684171992024c55881ad0d820ce43a886fb17921f0c660417587ea04be11a8c6c81a72ac411a8c6d07a2324409786cd02ea537464884031782180c3298cad01a605f434f88590c6e184c14f417d815e06fc4534175992208d46368175164e2fbc20b8cc902fa1b341ef417d86162ac40d683310ea21bec32e809282eb48ec097c417199102fe0408871076102a60498ab10147287445d80a901462c9c50e806505b606c491d8ccd0d820ce43a887550df61d2c0978409092632b405f817d014a166491d8ccd0376030429a91e1198e136c1e2929e817f0b6c50e80a3164e48ec66686c100ca2432054ca1d021e330420f8cc908360db40c28c9081470b6c50e81b10792028c37687530f620cc466683010616311c5f786131881028e50e80a3014f106c64840a3943a06c4054859900ca02fc0538cad267206040ba8bef01460f24005825906e6544c25984db29fe062c1fc8c4706023714978925e87f309040f989388793019416d8cc907921b1c4868181014a029c9148599195a546c49940a9814a02a21fac09305b62ac21e8c2db01250f26664842519210ea60a582fc874b0abc4554387802602021bac6cb047224f2194c4cf28c109161888432842302ec60541b5a476050491d85870b8e0bc20d5c08110260ec2096c3c9078101de3f9807700d601a44c84077937a019c529405583da015403b412b86760912049c09313862e1c52c81ab036a04ac5a5812d16ae0434166940717260ca41868210865306d452c8b87025a2d5c086812b16960b34a038b930126270c0d5832904232db4108868f16ed0ca60da8a59170e04b45ab810d02562d2c1669407172603c419686c10bc624141738ad109264d6c26d8386825b024c5c38a59036a04ac5a583a516da178c56893430ea21bec16b832901e20dd424984b3095a04b21bac3290da629640da812b16960e945b693430e9e1ebc1ba8b870c024d6c6328890874b0ca41cac2e324550dd60da812b16960c441868ad1008a2db2194c1b5170e04ac5a58a59172607d43d6875726862db41948311008a2b42194ca59036a04ac5a58b8703ea1eb43ab934316da0114074412b94b20dd45ab810d065204ac56881b50126270c0d58b872a4e2db49c887b30eaa1ea40fa8b930da60e5424991ec872b06d452c8b870126270c0d587b30eaa1ea40fa8b930d824b0c4d884ac870f06d452c8b870126270c0d587b30eaa1ea40fa8b930e9e1ebc3a8878b21b6141c5c88c270bfe16bc34d8b8c86eb2e1c0da837517260ca40958ad114b2549c99d8b6c8703027c04b84ba86eb0ca40da8093138615ec5b686c106ea2d8432880fd07020b1c31383870bfe13821c3c093138624ac1ca4381836a19442bd8b6d0d82024c4e18a5903561ecc3a787af0cf617fc17083f886eb04ac2348ad0865304ac56881b506522db41818b6108d206d41948b6d170e4e441ba8b93270e341a1bac12b15a20ca40da8b6d06062d840a18663264229645c3800b0da60e0424984a5093231945bb8b8d0c4a1abc9e683750b810e060958ad1136229645ab8329036a2db4360809313864c545bb43298256549c568412b836a024c194830f16da04ac1e74329836a2e1c2808a59065204ac5c981f50f4a1c149f2432994b22e1c0da8b6d06522d8408c81390e5a2e42194c1b514b22e1c1d48b6c836b0ca45b68b9707022b4452c81b516960c2c07441b586522db45cb838115a229645c38093070e2e4c9c3920f036a2d84a719390870f2e5c1c3883a872b106c5bb4387972e0e045688b870c260da45c884e9058e0ca45b68a59170e2e5c1c08ad101de024c4e181ab18822d84a6d952b24dd0ca65cb838115a204ac1944381a4760ca65c98093083e270a095c153194e2d2c52c812b172e0c44074412b994e054c52c8b4b2456024c4e1800b01d20c145b084090cb631044928b7e8127024c11a8b6c81272e1c049812b1725024e19687450d8e128c19482c705ae4e445a5809d15a2483c9308b610f4e1e8c9f0878b0f2e024c5c64329865213d41c343298f361d12049c745021e1b1c1968801241e024c9428b4b16c22e442d2939082570e540018395281212bc0df8b770256064c0578381062d04ae1ca94090da612bc3a2832902560b5c5a5832d2722189c04e8ad116ee2e1c1aa81bf0a722e34036822f04a649041d285a50a0a2d845cb83a9826e04621d2cb8717221454217942d295e4462095c1bf0a721d145c68b87092604ac1c343959a7a2e4c9c383950652) (q (ReplayFast.packedGroup 6 0x4c610880be81cb04c4650804500022a7425180cb063603940fa80bf043e05e4652421f808a04c46508a9d01ca07d405f8b1300021afca009285061204342c641f5808a17aa072c131000232840728a9c82632a7403f8ca1153a011436a8131194a08445f08613063d04c654e800102622c4c07784f5035e07d43d2870519c630fc10f8be107de306c1698092843f2a74108c2d9012504c602285eb153a01fe1e88c5a808b01fc652813124762c4c0678c9f027200042748a9d01de011465386131062316c049865b0e720c0461f413180fe329454e8045058e00041728613042103961cd846880ff2a7402282c7000201fc65084a309e60b9463d407f808a01fc6538c5a80ff2a7410a82c7035a1b0419c87510e7a1bec5138a9d008a0b8460d810d058e124c31e84af1c4e32640758130808b011454e863d00fe03945898be1043e000203fc04501ca2c4c5f08001046a2a740da8ca50c7a0932022c0e516262f840008a9d00fe011410fc21f194a093600983c8843f0b1c000923b04231a2c26d8468808b01fc5f08a9d01ca2c4c11a82111ac24cb4022892d069a1b5440b809304261d7a108c001079206d4652407f953a03945898be1043e316c11a8a0900fe09340098211187e4e9c0008093169e01942254211860e0844652424d953a087c62d823500fe0394589800117c203c40aa8d61036a18a402281f32966024a10fc00117c203c40728b13043e004c0aa421f861a02ec65240e597c203941858c5b060a30fc1888ca5054e18f45f080e50616316c049833b045a2e8c11a8a0906223294367800101e6054c10f83a52aa62a7490f80651caa077c1718c1a843f2f84072830b18b60c446528305187e0a9c922856303222e6c7278a9d000212643c18c9881cb00045f080f302a6039210ac1ad0d8219a41968a2f066e1d543858b130002072e28093e482cf215414f4113818e04b42c34109856e00de31380372806151408982a281ef26942148b12805b401401680f72a0a055207bc0031ffe00b49b3900708ce014473a812107562a5a016c00300a2002c1e080f7274e00b40b8842f049a226207bc3e9200100b6803804900063ffc0288e7502aa16ac01687db1f8e486c7ef40d180260e32024c04900a203da024d14701a2451c76d9003009201040a883e90006181c8a0913d02e212dc8e78155226a087c8a44049809205540b380f7228e01041f49141239e45240a884b70211012607b8003227a01048a383e92282473c005804882cf03dc001913d00a201048a383e92282473c76d800b02420554024c42f02e2180c494848100921b7a09ac12102a9012680180f700a203dc0249287229103de8a380d187ce447a024cedb005e52cc45b914700924dbc90d821d214e42ec13c8013042a234c38c81cb2255012602194b3116e01248ee854b264a1a0c43e816703e60b84040404980a2451c4108043115a012489e83c1259a1a2c1f19148809301444568edb224e012401788b7228e0b1ca59804301d6124c31e80d10d16452485d866f0026240ca2a8101106a44d406b845309222ca431c8ab319861f4408780f7026a499a1d4c00b00720ea2155c2ab12c1109e43c92330e810aae3e482ab04721a543b9871b0769070624b81c109361a1a212c7ef0b0d0aae64584b30dae47b411c846285370aac14d43ff87fe10942138c2888df0b449a9426384c6191c1d8828904e63f721fbc3e7298a0f9481c838f1e610d9e18594b280ab4ce402a434593e626e416d898c84eb177c4f341ff83c609d41b3848483c71c340aa40b7816e0f7c0f1820703fd078e24f8eef1cba119c77340b783c602dc841834518e647121a2c0b707722c820ffc931068a25220f1c1dd03c60fdc0ff908508de07ec7c38467126111be0fd81f9016e3baa1fbc1e303fe11bc1f383f688df07e405b84a108de0f9c73444a187ce3c6a0ffc1dd03fd127e1a28a5483c7127c1ef80b703c6080480984a107ce4102250c46f07ce3cc224fd28307610f7e1ef84a9201d078e0f18e7688ff00f425540c981921eec1e387c688fb075c0aa447780fa05520b0c23928760582239c8790d66502c2c884d686bf02041d881b106bd10c628b843088d332842518c7a889330747dd44339306292c521443191ae3a621cccfd3045e38f21cbc397073240c2126c603118d035606a824c885f010c94581710a9a145c28a88c726aa05f4a5d89030d42482c4ba440d818e300a1fcc2af06760cf445543f5807a34ea029c0531a5d0f7e1a28f2508ce405a1e4c0f10d6d00ee01d89031a5d0db68f1836c86e7007c8fd436da71a25ec2a04331802646aa147c28f05170c840ca828b1ca50c86144828d1d0d0a3e0aa8431051e39d2166c2cd15b228d41688ad4859b0b3451d82c9146d0b3616b82cd15d10ab600b800f1a5d097e2678448848b002c49141c18942125a0d8d42f01de03c45704113822611ea0d2c5791161040e08183b0806b00d479241819dfa22f2097c21b15020c0451f412785be1322074c4b32151034e88381048153029450d40a7814a00ac50d841d000100ae01589b10002029420c8a02814b1084000402b994e00ac052868f161502965b1802b80020cb410d802b102603b434780a3884e2f72015d22b010200ac196821b00020b1c051815516a604340528a1f024e08b437b85990e5e) (ReplayFast.packedGroup 6 0x4b41a3800326ce0d32031c0c72966018c8e2805a80f3011444b82390126107411c80451b4608d404d8375012601e45b58a57159e2e54362815d1692537400c8acf294a1ad45af4079808a19a42668235008a0054163941300f22dac567830f0f661d543858dc502be2d7c09c872d171d01e611c841d0125018e063806280db107403640378c4e005407182f5006d018e0418049040e00b201bc015018e18f42a183c1006e07048bb405b818e0c5c1de8036808b011430180030cd206fc06188852812031c01b80c9104e0cac0318ea7003e0a242d684190349011611a81bf00b6142a01bc015047200dc022406d84720584508405b802a016c11c806d28120112036c05b0472018c5968aa480b7106402d4063818e020c1d6804880b7502401bc0370b7201e201bc06d00c6016c01b8015058e2a7c67d87550e162a7c0df82350da6142c9498c9309b62c5403793e480f301b4031805b006e06fc00a8235018e101c3698d3d0f86142c31e9293092601e4057869f02fa313403788070f9a174c07e826503c610e203cc015058e08e454a8c7f02f6524a037c72d0b4501b602d806d00de018c11c840719062ec404e949280df101c644406d806e016c0c3869f015e06fc36987c30a1613540b4817e80c7016c01b82351512317420385b918a2018c0759423002a01b4060863f252501b60df81870a1608d404c869f015e24640df8169104a201c62992c501c20f6c199843b0a5e2292031c09d006e08d42038c51018e016c62e85b9151206fc57e8503034607146168063078a01b462b814f0ed601bc2248b6480df005406b8b55235501b609c92a1256a056a031c1bf07fa30d435285cf0b964d549ac876b029e01ba02dc037002a48ec36686031782194c02d80af02fa1a7c00188070c6e1aec42c94dd03ae03ec2ec8f8907b23e7a02dc407006e08e42eb865324762c3c3018493002a08d41638c7f19062a5462880ef00f21b1403d833517b6043461c94e3182500de2c3800b012a026c00a823518b20b1c60b8cfb0ea21cf420e8239013a00dc02d822f174216f43dd893d00c6052c0a7837b030d018e11c8c09046a316460b841d018e30f4036830100c6020a02dc09d083a325c02d822f1741016e2de8c17021e08e46048015046a31641638cfb0e9a0c740d6841d0f7604cc36d805b0156328c03692650cb6038c418406d8472302400a823518b20b1c60b8cfb0eaa1c2c0d6841d018e02f461e948b06020fa404185db0276401201bc23906660f1c1178c9718322e8406e893c802b08d400a80bf006e031c4434037846a00540368389018e0dd41cc8235002a02fc0638037072502fe11c8235002a10640368417157e0e240ba947e802b02fc0668015012a026c06388790686151409640bf817e005600a80e501be4e9c2d540df813a01b411c80de81cb027403682390006037e47285130e5a25dc47340bf81ca02fc2ac80df006e056205fc06d017d05664a883470c2a151a072c06d0b99037e1178252817f08e4434841d11b24e4200ac0cd017e20ec19f86c900da21e42e686272806037c0578259127616c400a88cc817f20ec05f40dd83be11ba05fc33f00da08e41af841d017d0336036823928fe059c0db823900da0394362809d1812305c20e81c717be03340ac815d076204e409b84db2356327461e80dd26bd071e11c806d018e537422383750a8a3f4a0dbc23928fe305c0bac2db1279059e036823928fe305c1ba82db013a01b4962851711c9045e0e081748213145c44f40c9818e03241cf93b28193031c5fc406f837e145488385390d4a0ff2036c22f046a01bc3e194090e2206fc28586d3039e030c626809b012a229c064857f00da22ac0f782990d2649f2036c2390802025404e809b0186189c036810911ea045c67386650411045e04e822f018e08e4420829f0c2630ba07ec2390f02210c260888107f61aa2037c06f022e06fc11c823501fa5024285809b013a02540618401110a201c0b38879037a0ec20b3c83329920a6428a860f0e5a182a07ec62701bd01be08b806f046a502469e800316e604242c540dfa806037a037c117046a2da411c80010d8a031c52980bd01360274566841901fa05740378b45239e059a08bc0c71fa5037e15f82c3022e037c23d41798faa1c5c2618514826303cc34e40839cea020c76783e71db9020e76e8ea50b5a01242b981c707d20f7476c8ed3096e4e9c0018ed51dbe3b5c45c83490bc211342af8ebb010652cc3a38e8e81073b7c024857301060a841578ead04f20db412540839dba0f9c76791c5025a4b12029c03900a60ee203fca7b088501d6040847c80372a74022801b17c201d462d85eb026101d603a8ca50002006c5f08a9d01ca0114186825b10a2326200dc075194a0114072922b18b62a74000800b09fa085404185ff0c1e185403f81b7187e050c33183230a3a05e460d836b003607ac57f4179953a06b403a8ca50d820ce43a8878b01ca00045138493095e326417d883d193d01fe54e804501ca48ac03f4083953a0114072922b18b601d465286c1000216bc64c8499021e0f4404180eb053d01d654e80e5008a000491d8b1301de05e462d81f50c2616bc64c810f09320da464f8b0f027201d41e8808283eb05e462d80e524762a740228be105ae02fa0bcca9d01ca48ec0228ca717c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d44182849914f900be0ae8613005e028c36487d50e8202ec3dc81ab05e202920aec02f0d92028c3ea874106f6184c05d896303a1028e01786c90146136c34440a386f6183430882c5000207ac17982fb0c1a184416280010d8a07ac051815d06d90bee3068611058a07ac05d82fa85e7033420a8c5e84db1d0419340ed858a0bc2051c61300fe000421081a2805f184c33f802f034603b45f695030002544c05140ed8c2600bc1af81a2805f03b43a1874d0cb60dec30980bb2a06069c0178001069e4a52076c611038a195c32c865b0cfe19341bd861301761b241b58351010200bc1a7815501da09b4179823f2a060dfc1be863d0a6e062c0fe834286ff507c539437d8102098a1bdc237014d0dae32d861301760204017834f02aa09341afc4292a060002017c081005d03b654080ed15e10d466358b2501020df4557434f85fe0c2c578426d84da4cac591434985fe0c2c51c432b805a25f2159c81b031103a635580e882cb141c0b242a78d660d3a12fc6c90c8908c61b5837e81fb108407e408b86f6022c00d42098096082203ec4d100f907f60f381c283af2c340cb4055a38a015207bc5d101ed06260168ffa825f18940fa40eb88e60ec206cc39101fe070a069c15529660a92067c2310765023654f8b7900ca03aa033c067011a3fcc13f9000811b0a2414190da80cf3e147968411076100ae91d922b26ce348c10886cd011a033c883921710b21554319862704be07f2005d23b1a464b1410886cd03ae00ac005867f0c7a229411981888057075c91d8d23258a071c8d582110a0a1b3403f8c2328c21a143ca877f0cae019c01582e3045a3c1c0f6801f04f603645bd406780ce078c22b8f07075a2b1a033c0d303022b1c0978067054d075e45f923b1a460acc25781d6856748ec69192c504221b3424382b304be0e0c119425f8c22097c4a1823285671b340c441fd91d208220c4d23b0eba47ac03a818924722b1a0ebc6810cfe48ec10888a500fe4e9c18b801b038e46ac0eb81fd1f760f9c7c341fd8bb210847348f891f261d9c1c64193881601d20b9c2270385046e03f92e1292a10dc31e89450b2e16dc0a040fba38a04b2072c2df045a07b2070d495069100d622780fb089500c643187dc803f00c400f803481170f3420380e08017184c005865b00fe499405d85f1038e098491c8193055e022ca4a92270665022e00592650176084432d83a9038e17c413082af2472022c04086b500821cb408d82b300fe1a044d5885923de12445da8523030a039407ac8c11d39039604982a506561084072400b80fe0d7c00581c2805f387c543815480171b3c1af80bb038e2e64040807f067610dc312863d0a86202405393a70732002ca14802f13561ffc132402f8ada2884225844f08764fec017838901f605cc07a8faf06a23ce207dc20703f2182207ac02f02e6055407d84790c0a07f417580f51e6d0e66308883f0e2e18b429b826486bf23ac05d81c7023618f43c185fb06bd0e4e3878af88653106c20c80c28017002c19440f78016167a00ac01501ed034600a80d0871f0054642438d802a0fda14dc015053504fe00a813e871700541f84345802a0d1212fc00b04bd0d8600a836082c700540b1402b802a00aa053c015014d0dee00a8a128153005405441ab802a06aa0dac01503690dd600a83fe81b3005406c4023802a008a014c01500510db600a84ea86d70054246435f80160fb21a5c00b15fd0d26005852080ef005403b41a7802a069a1a3c00b0fe10d0e005862e867f00543b04339802a1b8a19bc0150d71063e00a818e866b005446342ed802a0bb2039c00b00e50cce00a879c856b005415a4323802a202a18fc01513410c7600a8a4e8637002c4574309802a207a180c01513b10bee00a8b16828300540a042f5802a2e2a16bc01509b9021600a808485a7005453442c38016149a15fc01513c10ade00a8afa854f00545be41a9802a06a2151c01514c10a8600a869484f3002c1a54265802a214a12dc01511ed096600a891a84a7002c465424d802a204a125c00b0b8108f600a838e8473005495b41838016060a11ac0150c0d08be00a83ce843f002c28f42158016133a108c0151a5107d600593f083d7002c25e41cf802a388a0e3c0151b1d0716005840e8143005405041c3802a08f20dfc015038506de00a8990834b00544cc41a3802a27520c3c01513b905fe00a89ce82fb00544e84175802a275a0b3c015130d058600a899c82bf00544db415b802a27a20acc0151369053e00a8988829700544e4413b802a2852099c015141d044e00a89f4821b00544cd40fd802a27ca075c0151415039600a89b881c700544c640e1802a280206fc015140d037600a89bc819b00544fb40c9802a2892063c01513f9030e00a89da818300544e040bf802a265a05ec015132502be00a89c4815700544ef409d802a268a04dc0151309026600a8a30812b00544e5407b802a262a03cc01513f101b600a89fa80c700544d3405b802a27fa022c015137d00de4ca8015813a00dc02288db00f2005401b82e100b64714031822f018e3a7411a804504720fa44bb838b11dd00de11a8079008a031c11c822f00b64dbca5989af006e308c03688ec806f005411a82e7012a026c00583c7045e016c9b78079018e011401b843080b70114063811300b6) (ReplayFast.packedGroup 6 0x30aa08fc0230385046e09083af1479045e174939a807300e421b8169067d04260b692ec81eb07142da890e81db05bc42540d981b23a72075c71d01bd03a63158ac081c314440d040d98ce2033e59f8969033d01fe38b85168047008c15581cd004501d6407812680bf0c847294031806208aa011c07f019e008c1e1816d0da21b9c3b985c50b86092c11b8425144e102c03a40278b1e054410381fb1d2a0f847484023819e0364096831701c21dd419c807f01b204b4067831701c21dd436b85dd2852267c02f8531004e52cc11b8022804f063c5e64023804e033c03f8023012e05a415a80f4804701bc011405f8eea540c98987b500be008a06cc0cf01b221143e489bb019e0a8474e87732852230206cc0d901c31b4421240d9aa061b5c3ba87fb0a7608441189312819f000c9d386e681770acc01ac083040e0122013c02712c21b443bb950314be00d43b488ff26de1ef425a87790e5a14fa01aca5f0da217742a38777076e160422e8fd3175a020411b8034804f258436884b3017601049668026817712cc25782370ed21c4405d8a5f062e199410440bb8da24c4c0c780ce81730a5437540b784ce1f92053c0a5014e15246d690ed21de17641c48fef048e41940ce84bf0f821c8c0bb861f11ca08f41d840a7814a555c052803d109d02960528ebd1d960fa41ee8ec71d824e9c25b8235047a3b3476181530762020c3388a4d1ce502961f38eca8147235c0844063840e421a014c02b0b55008e03180230051018e20d840300c604cc09d8bb1022501cea8980811c3e12cc3698073014629dc2d585770c4200ac3c8851508ee08440e383c3030621ca051c0730102387c25986d3005e0b1c051851508ee02940538047087d029e25982570785029632081950c3618045838a9318ee076c2168341046a3462051c4b3005625b2045c00b0a29021e16380b680e71b4c2d386af005612cc173825723de2054422402f805e2f5c210817e805f05fc3e48409179d009e33686428017002c41d800b0056518401782f1004e2c741de88310d9230cc1b880e904c900be0da802b0d16002c41c94610d920b840e383350af9009e005883b001600ac418868b125a2c74013400b801632a4017400b810e01cc11b800b005624a46ec84b305ad021e005802b00e61f843f58237014e20c410f8b2b03fe021c0404073805620c4a81802b106220a44948dd9005e32a499e802b0386002c41888291252376417384b30caa1b242d4827914de0992017c02b001624a46ec84b31131002e005802b036a2262005c02b0d1600ac1b488310cae441c005402b814600ac05c80d900e600ac0518613011602e433b858527261b64052802f0c2202ec3648635292a1a2440c815d043e03ac0f480e1037a2d1c5a48ac509c63eb2075c8d1035604c407940e183d20f2c42486b080e700ac05180730cb2489a06cd233244d01ce039861106b101ce01580a30c2602e433b858527261b640528a7b0c1a184406c863500e6038446881c1279a0de40cb40e1805602e405186d914f6184c18040d9814a022c00f8613017215b401580a30cee16149c986d9065a00bc46181172a0e070443d924304d6047c0ec40b98056028c30686110c6618f40e8883f04be48ac0c680b914de091205cc0a50176184c0178a7b0c7a00ac91588f10d3204fc1d882d91b4500d615280ea8057028c01a84750c2202e40518035014a29ec017860d0c2618f425984af06b22cac081802b038621e42c98278805700ac18c81c2817329ec306861101b200d40518474806b02e401a8a7b0116028c30980bb0d921a24919811b1b461014478836718cd02e653d80350c7a022c05186110d921a2405c8849071502e605186c90d12196c3088073292a184c53d80350c7a029407081fd0f6e098c4784035806a08541c88a7b0c1a18440e180b912722124122403581461b24344808b0c2200d41ac81c506e216da01ad2330c22071432c80a514f6022c051802f0c2602ec36481bf03860b9c29481fd006a0a942d0408b83a20bc430880ed0c66074441f83910c7a022c6d687de8117022c07681d1072219643088633107e1b240cd934b10b10746051949481db028ca4a80a30c221b240768d3707ea0382076c0bb0c2603b404087d50a920576051802f043e2cac23088f881db18443068613186e4b84051c60d0c2203b4051407580ea152488d40a3814600bc30980bb0102055456b808102aa108412640a382ba184430680a3058a03fc0e18b3324550576051860d0c220b140f5826481e713b424a84a31505028e33f802f0c2602ec36486bb0faa0e4431280a3245602040ae80cb076207a407981aa82bb19fc3ea80a324561b2435d86250e8200bc30980bb02ba07a40d5830504da1b7c16581f082bb184c05d80a301021b2433f823707221d0430681d104fe09a40ae41d18faa48ac16b41ab93a612542518a4082bb23cc7a840a38cfe1b24309826d014619fc36486bb0c4a0e443ea802f0c2602ec3d0815d11ba125421380ca82bb184c33f86c90d761894052861107221f5401785052a0e109c8d681d4814b184c05d8080814719fc36486bb0c4a0e443ea8741005e184c05d80a305fe0c2c1368af315ce0b2406584990691028e33f86c90d7618941c887d50e8200bc3068613017609b447988a30102074470f8269059a)) (q (ReplayFast.packedGroup 6 0x1b74026821f1b5a0814024827d00461614012c2c7023e03dc0f54019823e00bc00c8095008a0154163800b05ca18f41718023000a016c0d28001079200940968115024101560178167008a17ac005852b014500be00c852b023e00bc08f80190a56015401182e5037a032a02ac055023e002c09986d500320254022805b02c617ac0b783110b0a48cc3de944480b7002c099817f0a560b8c0bb8cd30e7e1ea40de80c527aa000202ac11f003214ac20f805b0192002c017810f0132032c1728093004500be36a8045058e121c2c281ef037a53ea00cc52b003212c40a04019805e02542958045003215242c3801b00d6129c08f81d303fa01540ef8e96803314ac0e687ed06de11c443080190781024ea038000805f107c0174045808a107404940458126011421080c0808b004402240af80b20252022c105001602bc077800f035a024c06e8113252a1d3c3d780450ae20562022c0af0e5a07a496480448227002c00781c10226047c057830d02520a8a089c0ef001e002c0578161035a037408c8057026e044a094c0590045044e022872d02b10436127852d048103f6116809481df041401740df8a922a6c06f8b7500ca0b6c05240d985a211bc9b882bc812b0254210811f0022107c0a840d785ca008a04ac11f0022052c20e8094807b549c0114019843e0ab41b7803d04de07d43598018819b3cbc79e81f91ccd031e46a888b04e903160d981af005d02ae0eb811e80af1ec43aa874b0e160c3c280864f0562326c22d80c4803b0364a5940058102015c00e803f02d6004c69991db0f3e035c0e685eb000a0fcc0e8405780ae0072047c5eb023d0076001801d043e0ef2025c34b011e0524192401d810254140098549003a05c40118285009617ac332401d82e21524011863d005617ac007801d010a199418688e080971a2c05286730096023204ec66703e5015e25784b30022015c08f405f9116021c1d6805e810f222c597406980d201ac017407398622832036c1e5058209441a5405b805e1274064400f83b6003c0c1842100d9003e007807300b501e62f48fd280e7106407e405b801e006c20d80c6802f021c01b400f801e26c400585152a25003e02d800b025618940868a770d5e095c007861500e6020404e400f80b6002c09584b30d5e189453b86d3002e003c244843d08aa186440b817905c219840cc818b091d003e095805b030a01e4007862514ee1abc1e98257021a3a741b0802680f3016c03c84b3002e34bc1e1409d9c3e07ec2244079a39e1aba00bc05b0966003400b8377025d016e095800b021a016c063813f032a04c409d80650a060004077849902521cb40d5405b801601e4210805a80f304e436984b3021a16e408f842100f2027403084070226174c2998019178a131c40b80cd0932426204ec139025616e435e84b3013a101c089409d813a047c36981a7021a174c99c853300322f141b184c7019a205c3a08499123e0d940558a67145104e6210802e825706ec2838198821b057c082c4210125038e48a80bc81870cf409540bf8506055205ec29904c6008a05ad1c5077a075a03ac14d00ea008a04dc77d1116078a03dc59d1d0500de140829f004500be061802f017e02f401b402f805e02d4005810d12de00de0178037016a026c5d8807a817b00bc01b81b70016043432781a10d7a02d404d8139035213ec48480bd004608b40d086d503e2169c21180e2805f0414008802e820b0414396814e820b002c08680b5013601ec3d8874f0f5e0c3c4ac81a08187002c08640b5805e068420c89b101c501660dd814305ee0bf412a86ad016a1ccc1158059069502d605a834a805f068420e80be8047008c017801103a9008e08281750046002c0ae819f061e030c3aa870b03960002061c00b02ba008c0cf830f0d8245ac0614175820a0632011c1d513620414011801a818704140614167843e15220b2c0a70149058e05280a70a91041621081a3020a002c0c34105820a075425989b102ce093404081c50b7206147d8849902e90416011817c8023004491540d382c60c4419b4089a3820d3410940118d1e0b941ca85490eba18f40698db12a0a0d6c1ac80890022153c130827b03b1034e3ae800b05ca18f43da83950a92034c0b28387047a04140c08a8b1116058a11ec5b3220d034e28a80810a9208440e3822d03da1cb406988c904ba0e840114237843e16aa118c5d90001029e03080a7045f087c1a980528207490c22882050205087e6d683b50966070210ac21d023d082674185d91d09008e011832882e7008c0b941d78046075a00ac0230029006e011801a83ff008c14d400180460002054c0230151024e011809283fb008c1ba41fb804616220f8c02305d907ae011833283d3008c18e41db80460c220a0c0230281076601182f483ab008c16b4085804602120e8c023056d07360118264838b008c12d41c3804650ea0e0c023045d06f601189328357008c55241a5804630920d0c0230349067e0118ae28337008c59a4197804630a2064c0230191031e01180c68187008c061419580462c120c6c02314d5060e0118c7882ff008c55c4177804629e20b7c023148902660118098812b008c04a415d80462ff20a8c023175d04fe0118a908277008c63a413380462b0a098c02318f904b60118cd8824f008c66f41218046) (ReplayFast.packedGroup 6 0x25942ba94b907ce3a7200fc00d000e008c0108293001215b426280290422071c07294b91d3a0bbc1ce82eb003e009c74e878f07d63a6200fc00d2972007c262844f06ae1d6c39a80d5047500ae18f8209035500860068023000e0a4c004856d098a00a40108e8507ce39da010c00d0c76183c08f8aa901fe18d435d82e10526184c007802b013e025c4b28021238a52e4a67893907c20f4c4414021801a13141df81f5003601dc046844f060616e427e822314fe0084819402b801a0c7c21f83d70116407a014c00d03123ffc19581551fbe012c37a4009a74e001e004800701050026006800907be0f0c03b4009801a008c0168029000f0034011829d1d0a3a0c73f8e531d0e39bc23386710b5a09242a0859b0fa21f5c3ec91d90cf21bcc3a48e7d000e087408f832d05be045c18a40078b5a025410c8217000e08b400480f9001d00a6014821d03e100a60068041005a0a7404a822d001e002c01580290e4e1d4c170892d267e4e6c13a843519720002014c095005e0b84014402f801a02541168041005a0a74163800b005600bc36986af125a0d343208877267e09d4153843509b20f2a017c00d207a083481f903103ba19c408e89390266101c555402b81420c7c49694d680532c340e6400d808a00a4015800d00ce00c40178048805301140118035005600a40198fd2806b00ac00680bc8057011400680290056008c01a863d053a0cd401c8e9d1d32000c1f580628073003431e829d066a002c17082e502e6228401f80d104721f3410894550636055c04e40358056008c0228039006a00a40b6804c806b0b94007800b03e20b84006802903ba47140368013013e025c4b2829d025e17fc0748035077e006c0428303180229fc0ad80d9187501b60078029042207cc84d8555006a08cc00d808500de0c3c203910716062c22026c0291d3a018c1e592ed08ca009c068804c807300ac0118039001a004c09e40398082008c0068211274e00e414e402b808a099c1c3800d0056081c48b402f840600ba033c029040a081c052406180d2011202dc17b153100ce01f88a1016500c6014808304fa0292017c271216500ae006802901060a241388e56801b00342f8802f00550036017800d037200bc011888b006a0112015c00d00561e42017c00d0052000c018802f05261604022822d1fa64dbc358402f801a00c402d80450522000c1338029045a0fe4067804d003a0f2c233802e806301841498291023e0874007800d0006099c0148045006a00cc4968031267e0c4c8d6403180060a4c496811f044a089c157921b00ce1b4c108803080cf000c1e080aa806700a4067804d1d3a0f2c1778467006617942d687190e42476437992c7042e002407c4061801a016c2c08bad001a016c2c085f1023e00a40228fd3044e000c11a806101ea165c3584061801a0114014805b0b020a547e98003006a003c00b8ce7238a1ac202dc029001a01147e98041050e00da00bc31f002d015636a8594809704d40414017810616ec052400d802e012c006822d00aa011201ac02900690156011802905ce0abca598289009a036c198404d805201d200bc045009a015402582910526005c006822d001e00a42b6826706e61c7c3c982c7047e019c000832329061d4439e805b25da018c0ee921b09120efc08882a91829016e1d180610a81015602580290ada099c1488373008a0134249800d045a003c38f879305260b1c02a80670e520c8c000805b290612cc357875100ee2a5c08887e280cf039c2f7872d2735016e133802925da02d4031405585220a4c01480690176015435784450e5200042ce8f191cce3c5c3728f0280ab015402d831680ab000421180a8809b00a402582af1d3a0f9c031404b801a015402680db009646aa02ac02904ce019c14a806d008a015408480291166104c23282050406399a036c067052a099c006802900da011402a810b044a471472188030052042c02a92ed0206063c0f9870100e203b41a540718a2a071c48a406d801a00a4022810b03ca07740338055116e093c1288267045a003c038834b0052003408588b700da0aec0f38227044a093c2f88295045a01cc25981bf014601fc389861701ea024408140738c26168a036c2b90576093c116800f00d2002c052806d0b7501c600092ed041e002c21a4067853e0cd4022802900aa0f9444f4061a2360e8c338855a801b018408f833d00ce00340028088801b01840338071001a008c0148073051201d40224063811e07e4031408f80522e02044c585011101d60668207020d01ce01494b3008901c61bd811e801b008c11082af0f5601ac04d80db23b600341c9406b801627b2033c1f100c3023c030404d8052008c02680a507620a248688049074e22dc4bf844101e21164235807121ae019c86a842b21a5018608f922b0052011400580a280b723f47834055805201ca027c02b1029013613e80be807302cc3f38346805300a4022402f978e1792014c02900c215240b28257065a36b4026843718e200e40a9804f00aa4e9c2b690111e6a00bc287867503c10156028908a809f08bc2a4404d805201842a48165043e095c05886dd0676013c026843718e21ccc1a68074805f263c8b740298a920814163821f04b21b746d6804d009209f40118025245600bc01485ab2a4e03841c780e2805f))) (q (q (ReplayFast.packedGroup 5 0x8b404a850d003239b40ef8196800f002c00680130012001c008804500c2020c03d801d805208b400c40138016002400080850036004c022833b067a0b8c116850d0d85004e005800704ce004c00280090002021431e827b0056007402240138016001c1338081001a0004042801b000e099c009801f01a60822009c00d1d0a40f481990051e620c4408d4009800e00240168267000a18f4006805f05650026006802d002600040038267098a0e5c0da8a27004e00242c08020805b00340008013036a021400d80070b724014186800e804f1fd46b0835d008614f44a1854b04a60e12009c00d0016001c00982b3001a003c022806100f6070a009c00b0002001c133819280130034159828b010e0ebc4064001801a001c1338001081a004c004833b067a0964013802d015a05140b489ab24860dea016c0070002099c2068009067a096410f8482804f096410f826700a211fc3ae81910286051424189ab07aa16045cc82c311a20dec00580f3060e10ca009c001043e014c0068009067a0cec00382670002103410f8d370eba096423f81910906013c2c0848b00d623444a081bd06f6176416981b11e61002612b8001801218f400680070012000c1338005002612c413b84450efa02a420e8000802712cc004c00900260f0c006800704ce4e9c016827b005e021c34680c704610086006826713da00b4468865f077500260038009004218f41338005004e0112017c00d12164102014c1270622066a010c02119e2001a010c009000e099c00580450042009c02383c2804f0034a598087051e033c100828d1e39008600694b312820e7413980208013001c1338009000a00a4013802b87f2089411380c28053001c1338009000a0b9c15780278c7a09ea004c00905c64c0a004c00704ce047c00582e7055e07941e1800d008201f401640078046001c0b382e50011008672982011e3900260048044803f17640244009800e007c004863d001600740424009803e047c0038023044a089c0018009114218f4170863f053a075c0dd805910d9002600681dd001e0b1c0e782e100164714804801b29061d44392873d0011007e08f80070966007c49c81cc803f001c011800305c22072004c00d001e124c163820b00d20afc19b808d26a61d64075800f09260b1c257805b00ed001e0228023163a00340118007052e0a4400483cb1d3a52cc177839d019e072422f83351d31002600380230026002448180e480130034003802300260a5c148811f05c2002c49691c505f20e5c00481891ffe020c803887f1fbd0026006802a800f0034011802105be0cf419d822d000e0a4c0048613003e) (ReplayFast.packedGroup 4 0x29d4433927100ae237a002c045001e001c034816305b600040ff4003803610a41a24001801a000c00085ea8007000c01d80030026001400686d50002011405b80788027003436a800301ae03f490480451206062c7e9804900820082001c001000608dc00680a7043e0cb40228dad03ee159c091821b08ca4e5c0ce4003800201147e9800d01fa1f4c1de800d0026000c2c240138026160400680fd1b320082009c00d0002012407e400d800e00340538009000e003400c80a6801b002c0038045001e08547e988b700560034236803f002e00c40198100801b001c022800d004600240094023800e003410a80451fa612cc00580a3012e027c01a80fa801b001c02288b7001e002c919800d00460c341858243267e291a011c007006e01147e988b7001e002c0168893238a017401c802f002d006600c80228093087402a400584ce0012023c10d0045010e0578022808302e401140398702008a01ac0950c62008a019c147004500c61338736801b0034092402f99ce008a016c615004500ae1128094805300347f64027801a39da012c00d1fed008610e81ec803f0034741401984b2087c08f87fd1b5a08a40124013801a3fdc00183e71419002600782d50089001e0008b2100160034003801300120cf419d801105c601140308e830b3a)) (q (ReplayFast.packedGroup 2 0x8540028085000600340b1802906060c3c19b804314fe01940ad400d800a00041a284210035000e000800b000a021400d800f000e037c00185b90049000e0008002800b0014022800f000e01a40b182db000215240418215001600340218435258a0d54013400d801e0cbc02282db059e002c16e872d008e) (q (ReplayFast.packedGroup 1 0x54588400980d2167400f40058006001c000800f0012002c014830d0109000e02280010a92001c0058003007a48ac0514003801601140038001001e) (ReplayFast.packedGroup 0 0x3008a00042a48007000a17ac0058011116e007400480850622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28941 : (runProg 6 (evenMask 217) (s28941,get4 s28941 0) p28941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R (R Z7244 u82 82) u94 94),(R u1 Z3 1)⟩,⟨Z980,Z4860,Z980,Z980⟩,⟨Z2029,Z5588,Z2029,Z2029⟩,⟨Z2984,(R Z6591 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4180,Z7356,(R (R Z193 u76 76) u84 84)⟩,⟨Z1301,(R (R Z4995 u76 76) u106 106),Z1301,Z1301⟩,⟨Z2223,Z5762,Z2223,Z2223⟩,⟨Z3215,(R Z6760 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4468,Z7678,(R (R Z507 u76 76) u106 106)⟩,⟨Z1503,Z5142,Z1503,Z1503⟩,⟨Z2367,(R Z5986 u94 94),Z2367,Z2367⟩,⟨Z3446,Z6870,Z3446,Z3446⟩⟩,⟨⟨(R u15 Z735 15),Z4720,(R Z7809 u116 116),(R u15 Z735 15)⟩,⟨Z1813,(R (R Z5292 u84 84) u106 106),Z1813,Z1813⟩,⟨(R u113 Z2575 113),(R Z6250 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3708,Z7131,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R (R Z7269 u82 82) u116 116),(R u65 Z29 65)⟩,⟨Z1142,Z4889,Z1142,Z1142⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5637 u106 106),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6659,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4234 u84 84),(R (R Z7395 u116 116) u118 118),(R (R u70 Z295 70) u102 102)⟩,⟨Z1341,(R (R Z5029 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2253,Z5783,Z2253,Z2253⟩,⟨(R u127 Z3248 127),(R Z6780 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,(R Z4526 u106 106),(R (R Z7695 u94 94) u118 118),Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,(R Z7041 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z758,Z4756,(R (R Z7849 u116 116) u118 118),Z758⟩,⟨(R u40 Z1831 40),Z5469,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2669 u60 60),(R Z6330 u85 85),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3756,Z7151,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4084 u76 76),(R (R Z7292 u82 82) u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1236,(R Z4915 u76 76),Z1236,Z1236⟩,⟨(R Z2130 u106 106),Z5671,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z6696 u118 118),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4342 u106 106),Z7596,(R u70 Z380 70)⟩,⟨Z1390,(R Z5053 u76 76),Z1390,Z1390⟩,⟨Z2326,(R Z5840 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3268 63),Z6821,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4586,(R (R Z7727 u94 94) u116 116),(R u79 Z646 79)⟩,⟨Z1659,(R Z5224 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6154,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3582,Z7067,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z794 79),(R Z4780 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5522,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6482 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3800,(R (R Z7173 u82 82) u85 85),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,Z4140,Z7331,Z141⟩,⟨Z1285,(R Z4968 u76 76),Z1285,Z1285⟩,⟨Z2149,Z5726,Z2149,Z2149⟩,⟨(R u127 Z3164 127),Z6742,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4408,(R Z7642 u94 94),(R u65 Z447 65)⟩,⟨(R u124 Z1424 124),Z5111,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2351,Z5875,Z2351,Z2351⟩,⟨Z3324,Z6839,Z3324,Z3324⟩⟩,⟨⟨(R Z696 u6 6),(R Z4664 u106 106),Z7758,(R Z696 u6 6)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5255 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2536 113),(R Z6202 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3639,Z7112,Z3639,Z3639⟩⟩,⟨⟨Z934,Z4828,Z934,Z934⟩,⟨(R u38 Z1930 38),Z5548,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3868,(R Z7217 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4002,(R Z7248 u82 82),(R u1 Z12 1)⟩,⟨Z990,Z4865,Z990,Z990⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5598,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2990,Z6607,Z2990,Z2990⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4196 u84 84),(R Z7360 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1305,(R Z5002 u76 76),Z1305,Z1305⟩,⟨Z2236,Z5767,Z2236,Z2236⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6764 u85 85),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4482,(R Z7682 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1510,Z5149,Z1510,Z1510⟩,⟨Z2384,Z5994,Z2384,Z2384⟩,⟨Z3455,Z6874,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),(R Z4739 u76 76),Z7814,(R u79 Z742 79)⟩,⟨Z1818,(R (R Z5297 u84 84) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2598 49),Z6270,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3718,(R Z7135 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4052 u76 76),(R Z7279 u82 82),(R u65 Z34 65)⟩,⟨(R u88 Z1165 88),Z4894,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2050 40),Z5647,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3056 127),(R Z6667 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4242 u84 84),(R (R Z7450 u85 85) u116 116),(R u15 Z314 15)⟩,⟨Z1362,(R Z5033 u76 76),Z1362,Z1362⟩,⟨(R Z2263 u60 60),(R Z5818 u106 106),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 Z3252 127),(R Z6789 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z587,Z4540,(R Z7708 u94 94),Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6106,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,(R Z7047 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z762 15),(R Z4761 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1835 40),(R Z5490 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2673 u60 60),Z6411,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3762,(R Z7161 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4100 u76 76),(R Z7299 u85 85),(R u1 Z92 1)⟩,⟨Z1257,(R (R Z4923 u76 76) u84 84),Z1257,Z1257⟩,⟨Z2137,(R Z5692 u106 106),Z2137,Z2137⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R Z6703 u116 116) u118 118),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4358,Z7626,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1395,(R Z5062 u84 84),Z1395,Z1395⟩,⟨Z2330,(R Z5847 u106 106),Z2330,Z2330⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6826 u116 116),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4630,(R (R Z7731 u94 94) u116 116),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6163 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3604,(R Z7096 u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4809,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1881 38),Z5529,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u127 Z2841 127),Z6490,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3814,(R Z7178 u82 82),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z160,Z4150,Z7339,Z160⟩,⟨Z1289,(R Z4975 u76 76),Z1289,Z1289⟩,⟨Z2153,(R Z5732 u106 106),Z2153,Z2153⟩,⟨Z3177,(R Z6746 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z455,Z4422,Z7647,Z455⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨Z2355,Z5907,Z2355,Z2355⟩,⟨Z3366,Z6844,Z3366,Z3366⟩⟩,⟨⟨(R u70 Z706 70),Z4676,Z7762,(R u70 Z706 70)⟩,⟨Z1787,(R (R Z5261 u84 84) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2540 113),(R Z6215 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3645,(R Z7116 u118 118),Z3645,Z3645⟩⟩,⟨⟨Z962,Z4839,Z962,Z962⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5563,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2932 49),Z6551,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3879,(R (R Z7225 u82 82) u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R Z7253 u82 82),(R u65 Z21 65)⟩,⟨Z1037,Z4879,Z1037,Z1037⟩,⟨(R u40 Z2038 40),Z5607,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u124 Z3002 124),(R Z6618 u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4206 u84 84),(R Z7375 u118 118),(R u65 Z238 65)⟩,⟨Z1317,(R Z5009 u76 76),Z1317,Z1317⟩,⟨Z2241,(R Z5771 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3233 63),Z6769,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4498,(R Z7686 u116 116),(R u15 Z531 15)⟩,⟨Z1519,Z5153,Z1519,Z1519⟩,⟨(R Z2397 u106 106),Z6006,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3463,(R Z6878 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4744 u76 76) u106 106),Z7836,(R u79 Z747 79)⟩,⟨(R u40 Z1823 40),(R Z5304 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2633 113),(R Z6282 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3726,Z7141,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u76 76),(R (R Z7284 u82 82) u116 116),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4902,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2096,Z5657,Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6679 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4314,Z7573,(R u79 Z340 79)⟩,⟨Z1370,(R (R Z5039 u76 76) u106 106),Z1370,Z1370⟩,⟨(R u124 Z2276 124),Z5824,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3256 127),Z6813,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z591,Z4560,(R Z7718 u94 94),Z591⟩,⟨(R Z1627 u24 24),Z5183,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2493,Z6123,Z2493,Z2493⟩,⟨Z3539,(R (R Z7051 u82 82) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z766 15),Z4767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1846,Z5507,Z1846,Z1846⟩,⟨(R u113 Z2738 113),(R Z6443 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3767,(R Z7165 u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4120 u76 76),(R (R Z7305 u85 85) u118 118),(R u65 Z117 65)⟩,⟨Z1264,(R (R Z4927 u76 76) u84 84),Z1264,Z1264⟩,⟨Z2141,Z5709,Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R Z6711 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4372,(R Z7633 u94 94),(R u1 Z415 1)⟩,⟨Z1400,(R Z5070 u84 84),Z1400,Z1400⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6830 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z669,Z4640,Z7740,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3616,Z7102,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4816,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5535 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6515 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3842,(R Z7184 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z165,(R Z4162 u106 106),(R Z7343 u94 94),Z165⟩,⟨Z1293,(R Z4981 u76 76),Z1293,Z1293⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨Z3195,(R Z6751 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z475,(R Z4444 u106 106),Z7651,Z475⟩,⟨Z1464,(R Z5131 u106 106),Z1464,Z1464⟩,⟨(R u38 Z2359 38),Z5935,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3417,Z6851,Z3417,Z3417⟩⟩,⟨⟨(R u70 Z715 70),Z4690,(R Z7767 u116 116),(R u70 Z715 70)⟩,⟨Z1797,(R Z5269 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2544 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3690,(R Z7120 u94 94),Z3690,Z3690⟩⟩,⟨⟨(R Z966 u84 84),Z4848,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R Z5571 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z6559 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3934,(R Z7233 u82 82),Z3934,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R Z7260 u82 82),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z4884 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5613,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R Z3016 u106 106),Z6626,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4224 u84 84),(R Z7390 u118 118),(R u70 Z284 70)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5015 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2246,Z5776,Z2246,Z2246⟩,⟨(R u63 Z3239 63),Z6775,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4514,(R Z7691 u94 94),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),Z5166,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2401,Z6015,Z2401,Z2401⟩,⟨Z3488,(R Z6882 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R Z4748 u76 76),(R Z7844 u118 118),(R u79 Z751 79)⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R Z2645 u116 116),Z6290,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3735,Z7147,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4072 u76 76),(R (R Z7288 u82 82) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4909 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2108,Z5664,Z2108,Z2108⟩,⟨(R u124 Z3109 124),(R Z6690 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4324,(R Z7584 u94 94),(R u79 Z346 79)⟩,⟨Z1381,(R Z5044 u76 76),Z1381,Z1381⟩,⟨Z2300,Z5832,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z6817,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4572,(R Z7722 u94 94),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5191,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2504 u104 104),Z6139,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3559,Z7063,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z787 79),(R Z4774 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5514 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u38 Z2767 38),Z6455,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3794,Z7169,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,Z7324,(R u65 Z128 65)⟩,⟨Z1273,(R (R Z4934 u76 76) u84 84),Z1273,Z1273⟩,⟨Z2145,Z5713,Z2145,Z2145⟩,⟨(R u127 Z3153 127),Z6736,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4384,(R Z7638 u94 94),(R u65 Z437 65)⟩,⟨Z1408,Z5104,Z1408,Z1408⟩,⟨Z2347,Z5861,Z2347,Z2347⟩,⟨(R u127 Z3300 127),(R Z6835 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4654 u106 106),Z7754,(R Z692 u6 6)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5246 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2532 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3620,(R Z7107 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z888,Z4822,Z888,Z888⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5541,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u40 Z2871 40),(R (R Z6526 u94 94) u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3849,(R (R (R Z7191 u82 82) u85 85) u94 94),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4172,(R (R Z7350 u94 94) u116 116),(R Z189 u76 76)⟩,⟨Z1297,(R Z4988 u76 76),Z1297,Z1297⟩,⟨Z2212,Z5747,Z2212,Z2212⟩,⟨Z3199,(R Z6755 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z484,Z4456,(R Z7665 u118 118),Z484⟩,⟨(R (R Z1495 u85 85) u94 94),Z5135,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u38 Z2363 38),(R Z5962 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3433,Z6859,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z730 15),Z4706,(R Z7792 u118 118),(R u15 Z730 15)⟩,⟨Z1808,(R Z5276 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R Z6231 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3699,(R (R Z7125 u94 94) u116 116),Z3699,Z3699⟩⟩,⟨⟨Z973,Z4853,Z973,Z973⟩,⟨(R Z2024 u104 104),Z5581,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6566,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3980,(R Z7237 u82 82),Z3980,Z3980⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3994,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z4 1)⟩,⟨Z984,(R Z4861 u106 106),Z984,Z984⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5591 u106 106),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R Z2987 u60 60),(R Z6594 u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z4186,Z7357,(R u1 Z211 1)⟩,⟨Z1302,(R Z4996 u76 76),Z1302,Z1302⟩,⟨Z2224,Z5763,Z2224,Z2224⟩,⟨(R Z3224 u118 118),(R (R Z6761 u82 82) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4470,(R Z7679 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,⟨(R u38 Z2368 38),(R Z5987 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3451,(R Z6871 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),Z4726,(R Z7810 u118 118),(R u15 Z737 15)⟩,⟨Z1814,(R (R Z5293 u84 84) u106 106),Z1814,Z1814⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6254,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3710,Z7132,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4040,(R (R Z7270 u82 82) u118 118),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),Z4890,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2047 40),Z5639,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6662 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z300,(R Z4236 u84 84),(R Z7396 u116 116),Z300⟩,⟨Z1343,(R Z5030 u76 76),Z1343,Z1343⟩,⟨Z2255,Z5785,Z2255,Z2255⟩,⟨(R u127 Z3249 127),(R Z6781 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,Z4530,(R Z7696 u94 94),Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6027,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3496,(R (R Z7042 u82 82) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z759 15),Z4757,(R Z7851 u118 118),(R u15 Z759 15)⟩,⟨Z1832,Z5470,Z1832,Z1832⟩,⟨Z2670,(R Z6346 u85 85),Z2670,Z2670⟩,⟨Z3758,Z7158,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4092 u76 76),(R Z7294 u85 85),(R u65 Z70 65)⟩,⟨Z1247,(R Z4917 u76 76),Z1247,Z1247⟩,⟨(R Z2131 u106 106),Z5683,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R Z3119 u116 116) 124),Z6698,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4350,Z7618,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1392,(R Z5055 u76 76),Z1392,Z1392⟩,⟨Z2327,(R Z5842 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3272 63),Z6823,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4588,(R (R Z7728 u94 94) u118 118),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5225 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3589,(R (R Z7071 u85 85) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z810 u76 76),(R Z4781 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5525 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6483 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3810,(R Z7175 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z149,Z4142,(R Z7332 u94 94),Z149⟩,⟨Z1286,(R Z4969 u76 76),Z1286,Z1286⟩,⟨Z2150,Z5727,Z2150,Z2150⟩,⟨(R u127 Z3165 127),Z6743,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4410,Z7643,(R u65 Z449 65)⟩,⟨(R u124 Z1427 124),Z5112,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2352,Z5883,Z2352,Z2352⟩,⟨Z3326,Z6840,Z3326,Z3326⟩⟩,⟨⟨(R Z697 u6 6),(R Z4670 u106 106),Z7759,(R Z697 u6 6)⟩,⟨Z1765,(R Z5257 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R Z6203 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3641,Z7113,Z3641,Z3641⟩⟩,⟨⟨Z935,Z4834,Z935,Z935⟩,⟨(R u38 Z1932 38),Z5550,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3874,(R Z7222 u82 82),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R Z7249 u82 82),(R u1 Z18 1)⟩,⟨(R Z991 u24 24),Z4867,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u40 Z2035 40),(R Z5601 u106 106),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2991 u60 60),Z6611,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4198 u84 84),Z7361,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1306,(R (R Z5005 u76 76) u106 106),Z1306,Z1306⟩,⟨Z2237,(R Z5768 u106 106),Z2237,Z2237⟩,⟨(R (R Z3228 u94 94) u118 118),Z6766,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z512,(R Z4486 u106 106),(R Z7683 u118 118),Z512⟩,⟨Z1512,(R Z5150 u106 106),Z1512,Z1512⟩,⟨Z2390,Z5995,Z2390,Z2390⟩,⟨Z3456,(R Z6875 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z4740 u76 76),(R Z7816 u116 116),(R u79 Z743 79)⟩,⟨(R u40 Z1819 40),(R Z5299 u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2610 49),Z6274,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3719,Z7136,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4054 u76 76) u84 84),(R (R Z7280 u82 82) u116 116),Z35⟩,⟨(R Z1181 u85 85),Z4895,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u40 Z2055 40),Z5651,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 Z3057 127),Z6670,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4244 u84 84),(R (R Z7465 u85 85) u116 116),(R u15 Z317 15)⟩,⟨Z1364,(R Z5035 u76 76),Z1364,Z1364⟩,⟨Z2264,(R Z5819 u106 106),Z2264,Z2264⟩,⟨(R u127 Z3253 127),(R (R Z6790 u85 85) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z588,Z4542,(R (R Z7709 u94 94) u116 116),Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5178,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,(R Z6110 u85 85),Z2454,Z2454⟩,⟨Z3521,(R Z7048 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z763 15),Z4762,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1836 40),(R Z5491 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2706 49),Z6430,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3763,Z7162,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4106 u76 76),(R Z7301 u85 85),(R u1 Z104 1)⟩,⟨Z1259,(R (R Z4924 u76 76) u84 84),Z1259,Z1259⟩,⟨Z2138,Z5694,Z2138,Z2138⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z6706 u116 116),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4360,Z7629,(R u88 Z396 88)⟩,⟨Z1396,(R Z5063 u84 84),Z1396,Z1396⟩,⟨Z2331,(R Z5849 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3292 127),(R Z6827 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4634,(R (R Z7732 u94 94) u118 118),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5232 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3613,Z7097,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,Z5531,Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R Z6494 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3823,(R Z7180 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z161,Z4152,(R Z7340 u116 116),Z161⟩,⟨Z1290,(R Z4976 u76 76),Z1290,Z1290⟩,⟨Z2154,(R Z5734 u106 106),Z2154,Z2154⟩,⟨Z3186,Z6747,Z3186,Z3186⟩⟩,⟨⟨Z459,Z4424,Z7648,Z459⟩,⟨Z1452,(R Z5120 u106 106),Z1452,Z1452⟩,⟨(R u38 Z2356 38),(R Z5911 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3392,(R Z6845 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u70 Z708 70),Z4678,(R Z7763 u116 116),(R u70 Z708 70)⟩,⟨Z1788,(R Z5264 u84 84),Z1788,Z1788⟩,⟨Z2541,(R Z6218 u82 82),Z2541,Z2541⟩,⟨Z3647,Z7117,Z3647,Z3647⟩⟩,⟨⟨Z963,(R Z4842 u106 106),Z963,Z963⟩,⟨(R u38 Z1941 38),(R Z5567 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2940 113),Z6554,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3880,(R Z7226 u82 82),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R (R Z7254 u82 82) u116 116),(R u65 Z22 65)⟩,⟨Z1038,Z4880,Z1038,Z1038⟩,⟨(R u40 Z2039 40),Z5609,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u124 Z3004 124),(R Z6619 u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4208 u84 84),(R Z7385 u116 116),(R u70 Z275 70)⟩,⟨Z1318,(R Z5011 u76 76),Z1318,Z1318⟩,⟨Z2242,(R Z5773 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3234 63),Z6770,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R Z7687 u118 118),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),Z5154,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2398 u102 102),Z6007,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3464,(R Z6879 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),(R Z4745 u76 76),(R Z7837 u116 116),(R u79 Z748 79)⟩,⟨(R u40 Z1824 40),(R Z5307 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2634 113),(R Z6283 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3729,(R Z7143 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4066 u76 76),(R (R Z7285 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R u88 Z1218 88),(R (R Z4904 u76 76) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2104,Z5659,Z2104,Z2104⟩,⟨(R u124 Z3100 124),(R Z6682 u118 118),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4318,(R Z7575 u116 116),(R u79 Z341 79)⟩,⟨Z1371,(R (R Z5041 u76 76) u106 106),Z1371,Z1371⟩,⟨(R u124 Z2285 124),Z5827,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3257 127),Z6814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4564 u106 106),(R Z7719 u94 94),Z618⟩,⟨(R Z1628 u24 24),Z5186,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2501 u104 104),Z6130,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3543,(R Z7052 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),(R Z4770 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,Z5509,Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6446,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3774,Z7166,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u84 84),(R Z7306 u85 85),(R u65 Z118 65)⟩,⟨Z1265,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1265,Z1265⟩,⟨Z2142,(R Z5710 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R Z6731 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4374,(R Z7634 u94 94),(R u1 Z423 1)⟩,⟨Z1402,(R Z5072 u84 84),Z1402,Z1402⟩,⟨Z2343,Z5856,Z2343,Z2343⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6831 u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z671,Z4646,Z7743,Z671⟩,⟨Z1712,(R (R Z5240 u84 84) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R (R Z6175 u82 82) u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3617,(R Z7104 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z885 u22 22),Z4818,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1919 u102 102),Z5536,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6519 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3843,(R (R Z7185 u82 82) u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z174,(R Z4164 u106 106),(R Z7345 u94 94),Z174⟩,⟨Z1294,(R (R Z4984 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2162,Z5739,Z2162,Z2162⟩,⟨Z3196,(R Z6752 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z478,Z4448,Z7655,Z478⟩,⟨Z1470,Z5132,Z1470,Z1470⟩,⟨Z2360,(R Z5943 u116 116),Z2360,Z2360⟩,⟨Z3418,(R Z6853 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u94 94),Z4694,(R Z7768 u118 118),(R Z720 u94 94)⟩,⟨Z1798,(R (R Z5270 u84 84) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2545 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3691,(R Z7122 u94 94),Z3691,Z3691⟩⟩,⟨⟨(R Z967 u84 84),Z4849,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,Z5572,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6562 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3959,(R Z7234 u82 82),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R (R Z7262 u82 82) u116 116),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R Z4885 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5614,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z3018,Z6627,Z3018,Z3018⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R (R Z4226 u84 84) u106 106),Z7391,(R u86 (R u70 Z285 70) 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5017 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2247,Z5778,Z2247,Z2247⟩,⟨(R u63 Z3241 63),(R Z6776 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4516,(R Z7692 u94 94),(R u79 Z557 79)⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6018 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3489,(R Z6883 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z4750 u76 76),Z7845,(R u79 Z752 79)⟩,⟨Z1828,(R Z5447 u106 106),Z1828,Z1828⟩,⟨Z2654,(R Z6302 u85 85),Z2654,Z2654⟩,⟨Z3737,Z7148,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4074 u76 76),(R Z7289 u82 82),(R u65 Z63 65)⟩,⟨(R u88 Z1228 88),(R Z4910 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2109,Z5666,Z2109,Z2109⟩,⟨(R u124 Z3110 124),(R Z6691 u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z349,Z4326,(R (R Z7585 u94 94) u116 116),Z349⟩,⟨Z1382,(R Z5046 u76 76),Z1382,Z1382⟩,⟨Z2318,Z5834,Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z6818 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4574,(R Z7723 u94 94),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2505 u104 104),Z6146,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3572,Z7064,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z788 79),(R Z4776 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1866 u104 104),Z5517,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2775 u22 22),Z6459,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3795,(R (R Z7170 u116 116) u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,Z7328,(R u65 Z129 65)⟩,⟨Z1274,(R (R Z4936 u76 76) u84 84),Z1274,Z1274⟩,⟨Z2146,Z5714,Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R Z6737 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4400,(R Z7639 u94 94),(R u65 Z440 65)⟩,⟨Z1411,Z5105,Z1411,Z1411⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨Z3317,(R (R Z6836 u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u6 6),(R Z4656 u106 106),Z7755,(R Z693 u6 6)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5247 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2533 113),(R Z6194 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3632,Z7108,Z3632,Z3632⟩⟩,⟨⟨(R Z889 u22 22),Z4823,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5543,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2881 u24 24),(R (R Z6527 u94 94) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3854,(R (R (R Z7199 u82 82) u85 85) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4174,(R (R Z7351 u94 94) u118 118),(R Z190 u84 84)⟩,⟨Z1298,(R Z4990 u76 76),Z1298,Z1298⟩,⟨Z2214,Z5749,Z2214,Z2214⟩,⟨Z3200,(R Z6756 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z491,Z4458,Z7673,Z491⟩,⟨(R Z1496 u94 94),Z5137,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2364,(R Z5963 u82 82),Z2364,Z2364⟩,⟨Z3434,(R Z6860 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),Z4710,(R Z7795 u116 116),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z5285 u84 84) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z6234 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3703,(R (R Z7126 u94 94) u118 118),Z3703,Z3703⟩⟩,⟨⟨Z974,Z4855,Z974,Z974⟩,⟨(R Z2025 u104 104),Z5583,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),Z6567,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z3982 u84 84),(R (R Z7238 u82 82) u94 94),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R (R (R Z7246 u82 82) u94 94) u118 118),(R u1 Z5 1)⟩,⟨Z985,Z4863,Z985,Z985⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5592,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R Z2988 u60 60),(R Z6595 u118 118),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z4188,Z7358,(R u1 Z213 1)⟩,⟨Z1303,(R Z4998 u76 76),Z1303,Z1303⟩,⟨Z2229,Z5764,Z2229,Z2229⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6762 u82 82) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4474,(R Z7680 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1506,Z5145,Z1506,Z1506⟩,⟨Z2377,Z5990,Z2377,Z2377⟩,⟨Z3452,(R Z6872 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),(R Z4733 u76 76),(R Z7812 u116 116),(R u15 Z739 15)⟩,⟨Z1815,(R (R Z5294 u84 84) u106 106),Z1815,Z1815⟩,⟨Z2594,Z6255,Z2594,Z2594⟩,⟨Z3715,Z7133,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R Z7271 u82 82),(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),Z4891,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2048 40),Z5640,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6663 u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4238 u84 84),(R Z7429 u85 85),(R u15 Z308 15)⟩,⟨Z1355,(R Z5031 u76 76),Z1355,Z1355⟩,⟨Z2257,Z5787,Z2257,Z2257⟩,⟨(R u127 Z3250 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z585,Z4534,(R Z7701 u94 94),Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5174 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3510,(R Z7043 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z760 15),Z4758,(R (R Z7852 u116 116) u118 118),(R u15 Z760 15)⟩,⟨Z1833,(R Z5481 u106 106),Z1833,Z1833⟩,⟨(R Z2671 u60 60),Z6402,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3759,Z7159,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4096 u76 76) u106 106),(R (R Z7296 u85 85) u94 94),Z88⟩,⟨Z1248,(R Z4918 u76 76),Z1248,Z1248⟩,⟨(R Z2133 u106 106),(R Z5689 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3120 124),Z6699,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u70 Z390 70),Z4354,Z7622,(R u70 Z390 70)⟩,⟨Z1393,(R Z5059 u84 84),Z1393,Z1393⟩,⟨Z2328,(R Z5843 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3273 63),Z6824,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R Z7729 u94 94),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5228 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6159 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3601,(R Z7072 u85 85),Z3601,Z3601⟩⟩,⟨⟨Z811,(R Z4783 u84 84),Z811,Z811⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6486 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3811,(R Z7176 u82 82),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z158,Z4146,Z7333,Z158⟩,⟨Z1287,(R (R Z4972 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2151,Z5728,Z2151,Z2151⟩,⟨(R u127 Z3166 127),Z6744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4412,Z7644,(R u65 Z450 65)⟩,⟨(R u124 Z1433 124),Z5114,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u38 Z2353 38),(R Z5895 u85 85),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩,⟨⟨(R u70 Z702 70),(R Z4672 u106 106),(R Z7760 u116 116),(R u70 Z702 70)⟩,⟨Z1770,(R Z5258 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2538 113),(R Z6210 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3642,Z7114,Z3642,Z3642⟩⟩,⟨⟨Z960,Z4835,Z960,Z960⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5559 u106 106),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u49 Z2927 49),Z6546,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3875,(R Z7223 u82 82),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R Z7251 u82 82),(R u65 Z19 65)⟩,⟨(R Z992 u24 24),(R Z4876 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 Z2036 40),Z5604,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u124 Z2992 124),Z6615,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4200 u84 84),Z7371,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1307,(R Z5006 u76 76),Z1307,Z1307⟩,⟨Z2238,(R Z5769 u106 106),Z2238,Z2238⟩,⟨(R (R Z3229 u94 94) u118 118),Z6767,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4490,Z7684,(R u15 Z518 15)⟩,⟨Z1513,Z5151,Z1513,Z1513⟩,⟨(R (R Z2395 u102 102) u106 106),Z5998,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3458,(R Z6876 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z4741 u76 76),Z7833,(R u79 Z744 79)⟩,⟨Z1821,(R Z5300 u84 84),Z1821,Z1821⟩,⟨Z2619,Z6275,Z2619,Z2619⟩,⟨Z3724,Z7137,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4056 u76 76) u84 84),(R Z7282 u82 82),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4898,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6671,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4250 u84 84),(R Z7479 u85 85),(R u15 Z320 15)⟩,⟨Z1366,(R (R Z5036 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2273,(R Z5820 u106 106),Z2273,Z2273⟩,⟨(R u127 Z3254 127),(R Z6807 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z589,Z4544,(R (R Z7710 u94 94) u118 118),Z589⟩,⟨Z1606,Z5179,Z1606,Z1606⟩,⟨Z2477,Z6118,Z2477,Z2477⟩,⟨Z3522,(R Z7049 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z764 15),Z4764,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1837 40),Z5499,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2707 49),(R Z6438 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3764,Z7163,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4108 u76 76),(R Z7303 u85 85),(R u65 Z115 65)⟩,⟨Z1260,(R (R Z4925 u76 76) u84 84),Z1260,Z1260⟩,⟨Z2139,Z5704,Z2139,Z2139⟩,⟨Z3124,(R Z6707 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z406,Z4366,(R Z7631 u116 116),Z406⟩,⟨Z1397,(R (R Z5066 u84 84) u106 106),Z1397,Z1397⟩,⟨Z2338,(R Z5851 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3293 127),Z6828,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,Z7736,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3614,Z7099,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4813,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5532,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6495 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3830,(R Z7182 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,Z4158,(R Z7341 u118 118),Z162⟩,⟨Z1291,(R Z4979 u76 76),Z1291,Z1291⟩,⟨Z2155,(R Z5735 u106 106),Z2155,Z2155⟩,⟨Z3192,(R Z6748 u82 82),Z3192,Z3192⟩⟩,⟨⟨Z471,Z4426,(R Z7649 u116 116),Z471⟩,⟨Z1453,Z5127,Z1453,Z1453⟩,⟨(R u38 Z2357 38),Z5915,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3395,(R Z6846 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z710,Z4680,Z7765,Z710⟩,⟨Z1789,(R Z5265 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2542 49),(R Z6219 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3649,(R Z7118 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R Z964 u84 84),Z4844,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5568 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6555,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3881,(R (R Z7227 u82 82) u94 94),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u106 106),(R (R Z7255 u82 82) u118 118),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),Z4882,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2040 40),(R Z5610 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 Z3006 124),(R Z6623 u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),(R Z4210 u84 84),Z7387,(R u86 (R u70 Z276 70) 86)⟩,⟨Z1324,(R Z5013 u76 76),Z1324,Z1324⟩,⟨Z2243,Z5774,Z2243,Z2243⟩,⟨(R u63 Z3235 63),Z6771,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R Z7688 u94 94),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),Z5156,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6011,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3465,Z6880,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z4746 u76 76),Z7839,(R u79 Z749 79)⟩,⟨(R u40 Z1825 40),(R Z5309 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2635 113),(R Z6286 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3732,Z7144,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4068 u76 76),(R Z7286 u82 82),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4907 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2105,Z5660,Z2105,Z2105⟩,⟨(R u124 Z3101 124),(R Z6683 u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4320,Z7577,(R u79 Z343 79)⟩,⟨Z1375,(R Z5042 u76 76),Z1375,Z1375⟩,⟨(R (R Z2290 u76 76) u106 106),Z5828,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3259 127),(R Z6815 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4568,(R (R Z7720 u94 94) u116 116),(R u15 Z620 15)⟩,⟨Z1629,Z5187,Z1629,Z1629⟩,⟨(R Z2502 u104 104),Z6131,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3553,Z7058,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),(R Z4772 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1853,Z5510,Z1853,Z1853⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6450 u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3792,(R Z7167 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u84 84),(R Z7321 u94 94),(R u65 Z126 65)⟩,⟨Z1267,(R (R Z4931 u76 76) u84 84),Z1267,Z1267⟩,⟨Z2143,Z5711,Z2143,Z2143⟩,⟨(R u127 Z3151 127),Z6732,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4378,(R Z7635 u94 94),(R u1 Z426 1)⟩,⟨Z1405,Z5102,Z1405,Z1405⟩,⟨Z2344,Z5857,Z2344,Z2344⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6833 u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z677,Z4648,Z7744,Z677⟩,⟨(R u38 Z1723 38),(R Z5243 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3618,(R Z7105 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z886 u22 22),(R Z4819 u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1920 u102 102),Z5538,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R (R Z6522 u94 94) u116 116),Z2855,Z2855⟩,⟨Z3847,(R (R Z7186 u82 82) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z180,Z4168,(R Z7348 u94 94),Z180⟩,⟨Z1295,(R Z4986 u76 76),Z1295,Z1295⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨Z3197,(R (R Z6753 u82 82) u94 94),Z3197,Z3197⟩⟩,⟨⟨Z480,Z4450,(R Z7657 u116 116),Z480⟩,⟨Z1492,Z5133,Z1492,Z1492⟩,⟨Z2361,(R Z5947 u118 118),Z2361,Z2361⟩,⟨Z3420,Z6855,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),Z4696,Z7772,(R u15 Z726 15)⟩,⟨Z1799,(R Z5273 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2546 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3696,(R Z7123 u94 94),Z3696,Z3696⟩⟩,⟨⟨Z969,Z4851,Z969,Z969⟩,⟨Z2019,Z5573,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z6563 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z3976 u76 76),(R (R Z7235 u82 82) u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R Z7267 u82 82),(R u65 Z27 65)⟩,⟨Z1129,(R Z4886 u106 106),Z1129,Z1129⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5628,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3036 63),Z6655,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z4228 u84 84) u106 106),(R Z7392 u116 116),(R u86 (R u70 Z287 70) 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5018 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2249,Z5779,Z2249,Z2249⟩,⟨(R u63 Z3244 63),(R Z6777 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4522,(R Z7693 u94 94),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6019 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3491,(R Z7037 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z754 79),(R Z4751 u84 84),(R Z7847 u116 116),(R u79 Z754 79)⟩,⟨(R u40 Z1829 40),(R Z5457 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2666,(R Z6310 u85 85),Z2666,Z2666⟩,⟨Z3739,(R Z7149 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4076 u76 76),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u65 Z65 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4911 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,Z5668,Z2121,Z2121⟩,⟨(R u124 Z3113 124),(R Z6694 u118 118),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z353,Z4330,(R Z7587 u94 94),Z353⟩,⟨Z1388,(R Z5047 u76 76),Z1388,Z1388⟩,⟨Z2319,(R Z5838 u106 106),Z2319,Z2319⟩,⟨(R u63 Z3266 63),Z6819,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z643,Z4576,(R (R Z7724 u94 94) u116 116),Z643⟩,⟨(R u88 Z1650 88),(R Z5222 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2509 49),Z6147,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3575,(R Z7065 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4777 u84 84) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5520,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),Z6474,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3797,(R Z7171 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R Z7329 u116 116),(R u65 Z130 65)⟩,⟨Z1282,(R (R Z4959 u76 76) u106 106),Z1282,Z1282⟩,⟨Z2147,Z5716,Z2147,Z2147⟩,⟨(R u127 Z3162 127),Z6738,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4404,(R (R Z7640 u94 94) u116 116),(R u65 Z441 65)⟩,⟨(R Z1420 u60 60),(R Z5108 u106 106),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2349,Z5865,Z2349,Z2349⟩,⟨Z3318,(R (R Z6837 u94 94) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z694,(R Z4658 u106 106),(R Z7756 u116 116),Z694⟩,⟨(R Z1761 u102 102),(R (R Z5251 u84 84) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2534 113),(R Z6195 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3633,Z7109,Z3633,Z3633⟩⟩,⟨⟨Z917,Z4825,Z917,Z917⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5544 u106 106),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6534,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3861,(R Z7215 u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4176,(R Z7352 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1299,(R Z4991 u76 76),Z1299,Z1299⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨Z3201,(R Z6758 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z502,Z4460,Z7674,Z502⟩,⟨(R (R Z1497 u85 85) u94 94),Z5138,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u38 Z2365 38),(R Z5970 u85 85),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3437,(R Z6861 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),Z4712,Z7804,(R u15 Z732 15)⟩,⟨Z1811,(R Z5288 u84 84),Z1811,Z1811⟩,⟨(R u49 Z2550 49),Z6242,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3704,(R Z7127 u94 94),Z3704,Z3704⟩⟩,⟨⟨Z978,Z4856,Z978,Z978⟩,⟨(R Z2027 u104 104),Z5585,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,Z6571,Z2961,Z2961⟩,⟨(R Z3984 u84 84),(R (R Z7240 u82 82) u94 94),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4000,(R (R Z7247 u82 82) u94 94),(R u1 Z6 1)⟩,⟨Z986,Z4864,Z986,Z986⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5594,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z2989 u60 60),Z6599,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4194 u84 84),(R Z7359 u116 116),(R Z218 u6 6)⟩,⟨Z1304,(R Z5001 u76 76),Z1304,Z1304⟩,⟨Z2230,Z5765,Z2230,Z2230⟩,⟨(R Z3226 u94 94),(R Z6763 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z4476,Z7681,(R Z510 u106 106)⟩,⟨Z1507,Z5147,Z1507,Z1507⟩,⟨Z2378,Z5991,Z2378,Z2378⟩,⟨Z3454,Z6873,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),(R Z4737 u76 76),(R Z7813 u118 118),(R u15 Z741 15)⟩,⟨Z1817,(R (R Z5295 u84 84) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6262,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3716,(R Z7134 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4050 u76 76),(R Z7278 u82 82),(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),Z4893,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2049 40),Z5643,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6666 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4240 u84 84),(R (R (R Z7441 u85 85) u94 94) u116 116),(R u15 Z309 15)⟩,⟨Z1356,(R Z5032 u76 76),Z1356,Z1356⟩,⟨Z2260,(R Z5817 u106 106),Z2260,Z2260⟩,⟨(R u127 Z3251 127),(R Z6783 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z586,Z4538,(R (R Z7702 u94 94) u116 116),Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6103 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3512,(R Z7045 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z761 15),Z4760,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R Z5488 u106 106),Z1834,Z1834⟩,⟨(R Z2672 u60 60),Z6410,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3760,(R Z7160 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4098 u76 76),(R Z7297 u85 85),(R u1 Z91 1)⟩,⟨Z1256,(R Z4920 u76 76),Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R Z5690 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R (R Z6702 u116 116) u118 118),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4356,Z7623,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1394,(R Z5061 u84 84),Z1394,Z1394⟩,⟨Z2329,(R Z5844 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3274 63),Z6825,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5230 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6162 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3602,(R Z7074 u85 85),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),Z5528,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),(R Z6487 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3813,(R (R Z7177 u82 82) u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z159,Z4148,Z7338,Z159⟩,⟨Z1288,(R Z4973 u76 76),Z1288,Z1288⟩,⟨Z2152,Z5729,Z2152,Z2152⟩,⟨Z3175,(R Z6745 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),Z4420,Z7646,(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5115,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2354,Z5903,Z2354,Z2354⟩,⟨Z3357,Z6843,Z3357,Z3357⟩⟩,⟨⟨Z704,Z4674,(R Z7761 u118 118),Z704⟩,⟨Z1786,(R Z5260 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2539 113),(R Z6211 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3644,(R Z7115 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z961,Z4838,Z961,Z961⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5562,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u49 Z2930 49),Z6547,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3876,(R (R Z7224 u82 82) u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R Z7252 u82 82),(R u65 Z20 65)⟩,⟨(R Z995 u24 24),Z4878,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2037 40),Z5605,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u124 Z2995 124),Z6616,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4204 u84 84),(R Z7374 u116 116),(R u65 Z233 65)⟩,⟨Z1308,(R Z5008 u76 76),Z1308,Z1308⟩,⟨Z2240,(R Z5770 u106 106),Z2240,Z2240⟩,⟨(R u63 Z3232 63),(R Z6768 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4494,(R (R Z7685 u116 116) u118 118),(R u15 Z519 15)⟩,⟨Z1516,Z5152,Z1516,Z1516⟩,⟨(R (R Z2396 u102 102) u106 106),Z5999,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3460,Z6877,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R Z4743 u76 76),(R Z7835 u118 118),(R u79 Z745 79)⟩,⟨Z1822,(R Z5303 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2632 113),Z6278,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3725,Z7139,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4062 u76 76),(R Z7283 u82 82),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4900,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2084,(R Z5656 u106 106),Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z6675,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4252 u84 84),(R Z7567 u94 94),(R u79 Z335 79)⟩,⟨Z1369,(R (R Z5038 u76 76) u106 106),Z1369,Z1369⟩,⟨(R u124 Z2274 124),Z5823,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3255 127),Z6808,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z590,Z4550,(R Z7711 u94 94),Z590⟩,⟨Z1618,Z5180,Z1618,Z1618⟩,⟨Z2492,Z6122,Z2492,Z2492⟩,⟨Z3536,(R (R Z7050 u82 82) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z765 15),Z4765,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1838,Z5503,Z1838,Z1838⟩,⟨(R u49 Z2719 49),(R Z6442 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3765,(R Z7164 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u76 76),(R (R Z7304 u85 85) u116 116),(R u65 Z116 65)⟩,⟨Z1262,(R (R Z4926 u76 76) u84 84),Z1262,Z1262⟩,⟨Z2140,Z5706,Z2140,Z2140⟩,⟨(R u63 Z3127 63),(R Z6710 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4370,(R Z7632 u118 118),(R u1 Z414 1)⟩,⟨Z1399,(R Z5069 u84 84),Z1399,Z1399⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨(R u127 Z3294 127),(R Z6829 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4638,(R Z7738 u116 116),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6170 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3615,Z7101,Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4815,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5534,Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R Z6503 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3832,(R Z7183 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z164,Z4160,Z7342,Z164⟩,⟨Z1292,(R Z4980 u76 76),Z1292,Z1292⟩,⟨Z2156,(R Z5737 u106 106),Z2156,Z2156⟩,⟨Z3194,(R (R Z6749 u82 82) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z472,Z4432,(R Z7650 u118 118),Z472⟩,⟨Z1455,Z5128,Z1455,Z1455⟩,⟨Z2358,Z5931,Z2358,Z2358⟩,⟨Z3397,Z6847,Z3397,Z3397⟩⟩,⟨⟨(R u70 Z712 70),Z4684,(R (R Z7766 u116 116) u118 118),(R u70 Z712 70)⟩,⟨Z1796,(R Z5267 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2543 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3651,(R Z7119 u94 94),Z3651,Z3651⟩⟩,⟨⟨(R Z965 u84 84),Z4845,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1978 40),(R Z5569 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),(R Z6558 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3885,(R Z7228 u82 82),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u106 106),(R Z7256 u82 82),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),(R Z4883 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5611,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3009,(R Z6624 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R Z4216 u84 84),(R Z7389 u116 116),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1330,(R (R Z5014 u76 76) u106 106),Z1330,Z1330⟩,⟨Z2244,Z5775,Z2244,Z2244⟩,⟨(R u63 Z3237 63),Z6774,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R Z7689 u94 94),(R u79 Z555 79)⟩,⟨(R Z1525 u22 22),(R Z5165 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6014,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3467,(R (R Z6881 u116 116) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),(R Z4747 u76 76),(R Z7841 u116 116),(R u79 Z750 79)⟩,⟨Z1826,(R Z5311 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R Z6287 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3733,Z7146,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4070 u76 76),(R (R Z7287 u82 82) u116 116),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4908 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2107,Z5662,Z2107,Z2107⟩,⟨(R u124 Z3107 124),Z6687,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4322,(R Z7583 u94 94),(R u79 Z344 79)⟩,⟨Z1376,(R Z5043 u76 76),Z1376,Z1376⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z6816 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4570,(R (R Z7721 u94 94) u118 118),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),Z5189,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2503,Z6138,Z2503,Z2503⟩,⟨Z3557,Z7062,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z786 79),(R Z4773 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1859,Z5511,Z1859,Z1859⟩,⟨(R u38 Z2756 38),Z6454,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3793,(R Z7168 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,Z7322,(R u65 Z127 65)⟩,⟨Z1268,(R (R Z4933 u76 76) u84 84),Z1268,Z1268⟩,⟨Z2144,Z5712,Z2144,Z2144⟩,⟨(R u127 Z3152 127),Z6735,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4382,(R Z7637 u94 94),(R u65 Z434 65)⟩,⟨Z1406,Z5103,Z1406,Z1406⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R Z6834 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z683,(R Z4652 u106 106),(R Z7745 u116 116),Z683⟩,⟨Z1736,(R Z5244 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3619,Z7106,Z3619,Z3619⟩⟩,⟨⟨(R Z887 u22 22),Z4820,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1922 u102 102),Z5539,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R (R Z6523 u94 94) u116 116),Z2859,Z2859⟩,⟨Z3848,(R Z7187 u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4170,(R Z7349 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1296,(R Z4987 u76 76),Z1296,Z1296⟩,⟨Z2191,Z5742,Z2191,Z2191⟩,⟨Z3198,(R Z6754 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z483,Z4454,Z7662,Z483⟩,⟨(R (R Z1494 u85 85) u94 94),Z5134,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u38 Z2362 38),Z5958,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3432,Z6858,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R Z7788 u116 116),(R u15 Z727 15)⟩,⟨Z1800,(R Z5274 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2547 49),(R Z6230 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3697,(R Z7124 u94 94),Z3697,Z3697⟩⟩,⟨⟨Z972,(R Z4852 u106 106),Z972,Z972⟩,⟨Z2022,Z5577,Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z6564 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3978,(R (R Z7236 u82 82) u118 118),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R Z7268 u82 82),(R u65 Z28 65)⟩,⟨Z1141,(R Z4888 u106 106),Z1141,Z1141⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5635 u106 106),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3037 63),Z6658,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4232 u84 84),Z7394,(R u86 (R u70 Z290 70) 86)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5020 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2251,Z5780,Z2251,Z2251⟩,⟨(R u63 Z3247 63),Z6778,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,Z4524,(R (R Z7694 u94 94) u116 116),Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5169,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3493,(R Z7040 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z757 79),Z4754,(R Z7848 u118 118),(R u79 Z757 79)⟩,⟨(R u40 Z1830 40),(R Z5466 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2668 u60 60),(R Z6319 u85 85),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3741,(R Z7150 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4078 u76 76),(R (R Z7291 u82 82) u116 116),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1235,(R (R Z4914 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2122,Z5669,Z2122,Z2122⟩,⟨(R u124 Z3116 124),(R Z6695 u118 118),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4332,(R Z7594 u116 116),(R (R Z374 u6 6) u24 24)⟩,⟨Z1389,(R Z5051 u76 76),Z1389,Z1389⟩,⟨Z2321,(R Z5839 u106 106),Z2321,Z2321⟩,⟨(R u63 Z3267 63),Z6820,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4580,(R Z7726 u94 94),(R u79 Z645 79)⟩,⟨(R Z1655 u94 94),(R Z5223 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2510 49),Z6151,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3578,(R Z7066 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z793 79),(R Z4779 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1868 u116 116),Z5521,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2824 63),Z6476,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3799,(R Z7172 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z139,Z4138,(R Z7330 u118 118),Z139⟩,⟨Z1283,(R Z4966 u76 76),Z1283,Z1283⟩,⟨Z2148,(R Z5725 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3163 127),Z6740,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4406,(R (R Z7641 u94 94) u118 118),(R u65 Z446 65)⟩,⟨Z1421,Z5109,Z1421,Z1421⟩,⟨(R u38 Z2350 38),Z5870,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3320,(R Z6838 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u6 6),(R Z4660 u106 106),(R Z7757 u118 118),(R Z695 u6 6)⟩,⟨(R Z1762 u106 106),(R Z5254 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2535 113),(R Z6198 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3637,Z7110,Z3637,Z3637⟩⟩,⟨⟨Z922,Z4827,Z922,Z922⟩,⟨(R u38 Z1929 38),Z5547,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2912,Z6535,Z2912,Z2912⟩,⟨Z3866,(R (R Z7216 u82 82) u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4178,Z7354,(R (R Z192 u76 76) u84 84)⟩,⟨Z1300,(R Z4992 u76 76),Z1300,Z1300⟩,⟨Z2219,(R Z5761 u106 106),Z2219,Z2219⟩,⟨Z3209,(R Z6759 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z506 u76 76),Z4466,Z7677,(R Z506 u76 76)⟩,⟨Z1501,(R Z5141 u106 106),Z1501,Z1501⟩,⟨(R u38 Z2366 38),Z5982,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3439,Z6869,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z734 15),Z4718,(R Z7805 u116 116),(R u15 Z734 15)⟩,⟨Z1812,(R Z5289 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2551 49),Z6246,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3706,Z7129,Z3706,Z3706⟩⟩,⟨⟨Z979,Z4858,Z979,Z979⟩,⟨(R Z2028 u104 104),Z5587,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6583,Z2965,Z2965⟩,⟨Z3990,(R (R Z7243 u82 82) u94 94),Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28941 ok28941)
