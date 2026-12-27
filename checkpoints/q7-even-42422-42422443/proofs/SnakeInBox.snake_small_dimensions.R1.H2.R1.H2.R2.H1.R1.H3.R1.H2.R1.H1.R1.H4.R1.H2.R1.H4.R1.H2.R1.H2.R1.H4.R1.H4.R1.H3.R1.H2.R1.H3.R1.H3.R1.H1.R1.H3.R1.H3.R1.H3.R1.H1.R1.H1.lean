import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 9002956965054864048184) (lf 57349)) (node (lf 1581217) (lf 112160655704092) (lf 1581217) (lf 1581217)) (node (lf 1071970524325265550) (lf 118753631862820) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147479) (lf 909808493555646484) (lf 8121147479) (lf 8121147479))) (node (node (lf 9739988966106397196292) (lf 1116999922186387510) (lf 1098987168515031110) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 16912449620) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601495457816) (lf 6124985639985762959368) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 139105067245805) (lf 1062930883168403476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892968591) (lf 138548129792016) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 963875879145603136) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 7969840191345168711688) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 111057654333476) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 109964048203800) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 9298122896727891165262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1135039063399416012) (lf 7969741114352389636108) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3260743) (lf 846770194608521258) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 3441023) (lf 7748524327043827548220) (lf 1204359)) (node (lf 12282355879) (lf 105565330604086) (lf 12282355879) (lf 12282355879)) (node (lf 1089988771729391762) (lf 1098979471933562936) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122617) (lf 6789167512429386874900) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 2885804043) (lf 131954818441328) (lf 1098993765584797778) (lf 2885804043)) (node (lf 16443220153) (lf 8043645207327418089526) (lf 16443220153) (lf 16443220153)) (node (lf 137453652033738) (lf 828737101985251336) (lf 137453652033738) (lf 137453652033738)) (node (lf 1056863) (lf 801734195516096548) (lf 1056863) (lf 1056863))) (node (node (lf 1812111379) (lf 981894679593959440) (lf 1812111379) (lf 1812111379)) (node (lf 139101174472891) (lf 117661436018774) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 7748542312855034740744) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1099008059235991588) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 136353133035544) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 7453313345080875483148) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 8707691962986127622194) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 1062952873400959036) (lf 4630618117)) (node (lf 129205167055019) (lf 13691781184) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610181) (lf 972888576562495562) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284696) (lf 7231970434992514236436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9887580933094851559428) (lf 1135024766928781398) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 9298122883533751631926) (lf 135801968418983) (lf 135801968418983)) (node (lf 2097368) (lf 8707610875103090622472) (lf 2097368) (lf 2097368)) (node (lf 1153058960071049406) (lf 1098976173398310948) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 46731190542357) (lf 9298275985030361579536) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806208975238779568160) (lf 1117010368754810966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 1098953083654471688) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 846767996390572070) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228684) (lf 100066027552796) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410416455883) (lf 74773166784520) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679251) (lf 882782498953134092) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 7231970454783723536440) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 1671363) (lf 972885277826285636) (lf 4764852231)) (node (lf 96218744414351) (lf 13826097230) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 129749620686943) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 891794096254402580) (lf 16846250203) (lf 16846250203))) (node (node (lf 918820095354028164) (lf 900805697044971536) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16711622839) (lf 981894682815184960) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 8707664918298619166728) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 103361072824356) (lf 2105537) (lf 2105537))) (node (node (lf 14429642887) (lf 14362001432) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 138552156323924) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 801717702841630732) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 972868785151868966) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 8855274910680699322396) (lf 1564827) (lf 1564827)) (node (lf 112713566560397) (lf 1062926485121916940) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867093) (lf 972854492306014220) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342697) (lf 7748524324844804292664) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548869) (lf 3506553) (lf 9002983986652628320312) (lf 548869)) (node (lf 417827) (lf 8043708243428550230044) (lf 417827) (lf 417827)) (node (lf 184725470298128) (lf 129749620613156) (lf 184725470298128) (lf 184725470298128)) (node (lf 16712130803) (lf 81370840072212) (lf 16712130803) (lf 16712130803))) (node (node (lf 1188963496839159812) (lf 107214866645050) (lf 972888577166475338) (lf 1188963496839159812)) (node (lf 16308986035) (lf 131956025983066) (lf 16308986035) (lf 16308986035)) (node (lf 16711885015) (lf 6936642379230459625480) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719037) (lf 9003074038853966594068) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1140973577) (lf 9297978747454954586128) (lf 1140973577) (lf 1140973577)) (node (lf 9224227824150620029082) (lf 1135012667535818816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 9002857859474782650376) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 115455700910116) (lf 3178773) (lf 3178773))) (node (node (lf 14698127515) (lf 981890277923356696) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504384708614) (lf 9150666037728258162766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 6789167508031340363788) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 891806190882308138) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 878307490117713936) (lf 8707755018878469062716) (lf 1335435)) (node (lf 15503646887) (lf 131953610063926) (lf 15503646887) (lf 15503646887)) (node (lf 48933972369477) (lf 972885278027612228) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 801722104512135188) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9597722763) (lf 119860459233370) (lf 1098997064119582808) (lf 9597722763)) (node (lf 134153036562610) (lf 981894682144096310) (lf 134153036562610) (lf 134153036562610)) (node (lf 1126020317460381850) (lf 909801896485879816) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 909407) (lf 93465468026916) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 981896878617214992) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 113263120121934) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 8707773004689676255240) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8707664934791293583398) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280084) (lf 981897974504865816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119310502109321) (lf 107764958093380) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211053) (lf 828739304229896204) (lf 7584211053) (lf 7584211053)) (node (lf 3359063) (lf 882803390479368242) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 107212853379100) (lf 891820485338775620) (lf 9463472261)) (node (lf 1053937981793255562) (lf 119859653066816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995510293) (lf 1098989367538212938) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 7969840197942238478356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1206980094371930116) (lf 819734300642705424) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651925142) (lf 8855301948771138011194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181638816) (lf 7231889363602151653384) (lf 17181638816) (lf 17181638816)) (node (lf 8658067521) (lf 909828284765110308) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981046450943836164) (lf 864776894657298456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 1135026966287581274) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 666609713080860684) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 7748515307749944885286) (lf 3457327) (lf 3457327))) (node (node (lf 778273) (lf 13691486236) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 666609717040283660) (lf 120410282221707) (lf 120410282221707)) (node (lf 7718199347) (lf 7453376395475658784780) (lf 7718199347) (lf 7718199347)) (node (lf 3277149) (lf 846777891189915704) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 107759119597636) (lf 10134560903)) (node (lf 1581231) (lf 16107798640) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 630578717038575624) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 8707773011286746021908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301739535) (lf 9150287701274697891856) (lf 5301739535) (lf 5301739535)) (node (lf 2039993) (lf 927853686309896256) (lf 2039993) (lf 2039993)) (node (lf 1990887) (lf 7305739390291907379208) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 945863679390810148) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 16912449560) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459212463387459588) (lf 1080983771027472474) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441399517284) (lf 891789696731217932) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506497) (lf 1062940778773053478) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 7600923335263932383260) (lf 1318945) (lf 1318945)) (node (lf 112713499443340) (lf 909808494965243924) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724918087124272316500) (lf 1062926485121892364) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3260781) (lf 8707755016679445807160) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 1062950674377801784) (lf 155659)) (node (lf 160531180961796) (lf 1080949679992766492) (lf 160531180961796) (lf 160531180961796)) (node (lf 50033483997203) (lf 882798991828877354) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880279) (lf 6936723450620822208532) (lf 16577880279) (lf 16577880279))) (node (node (lf 13490004101) (lf 927848738507571264) (lf 1098989367538286666) (lf 13490004101)) (node (lf 8929061901273685835922) (lf 138555109113976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 7748299118475156291592) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 882796790993436708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9731956873) (lf 864770298930003984) (lf 9731956873) (lf 9731956873)) (node (lf 35738222026781) (lf 9298122889031309770816) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 882780299929878536) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 118754235842596) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 113263120072728) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 1135024762163740756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 9002776796880513089548) (lf 16175194347) (lf 16175194347)) (node (lf 3178833) (lf 972870984980430890) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 107214597963800) (lf 9002920938456868274236) (lf 7158066364012550996100)) (node (lf 1368201) (lf 13423296570) (lf 1368201) (lf 1368201)) (node (lf 64327672045651) (lf 1062957271447494724) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 7305739396888977145876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476787339) (lf 113260637093966) (lf 129749620686940) (lf 11476787339)) (node (lf 1499191) (lf 1117004869988712502) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 74773770305544) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 882803388063301668) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 981863889644453904) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 1117005970708299854) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 8707809033486695284744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 7305739406784581795878) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186381) (lf 131948912214040) (lf 103914386186381) (lf 103914386186381)) (node (lf 118760746303624) (lf 666607518017028104) (lf 118760746303624) (lf 118760746303624)) (node (lf 8657969257) (lf 7305757406889440149516) (lf 8657969257) (lf 8657969257)) (node (lf 3539287) (lf 909824988243640370) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 909834883042984004) (lf 13221601413)) (node (lf 61026049777679) (lf 1671368) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106587207) (lf 1098993765584724050) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 9002857866071852417044) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321394720901) (lf 963849490866044944) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737953558553) (lf 8043744288718243676218) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 8707628889501600137224) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 1062950674377408548) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 1134992876326060056) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526433) (lf 981897982155374670) (lf 12953526433) (lf 12953526433)) (node (lf 15906726059) (lf 7305577262904345001996) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 8707745999584586399782) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 119857237147676) (lf 778263) (lf 778263)) (node (lf 129206509461643) (lf 882782499154460684) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 9002902897670079692812) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 7305793459875714990136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 9003074065242245660740) (lf 13355835527)) (node (lf 1581201) (lf 117661569302606) (lf 1581201) (lf 1581201)) (node (lf 1108004270018969750) (lf 7231754255613330292744) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329235005) (lf 945837292588253204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 67624059232307) (lf 1117004870659801152) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925283) (lf 828737104401334280) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1062957271447273508) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210772) (lf 927841584031383576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 125907840344261) (lf 963883575726997582) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127639757) (lf 76971988254732) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195205) (lf 9003074048749571244070) (lf 3195205) (lf 3195205))) (node (node (lf 2214797329) (lf 9298023790048298139676) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 1062930883168428052) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 9003074034455920082956) (lf 16712114419) (lf 16712114419)) (node (lf 3285391) (lf 909828285973217336) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 882808887232200764) (lf 1204357)) (node (lf 1315106069256880132) (lf 9298239962830412316700) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 1062947375842844722) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 7969741118750436147220) (lf 16577650871) (lf 16577650871))) (node (node (lf 1006739467) (lf 1116999922857476160) (lf 115455700992082) (lf 1006739467)) (node (lf 12685041813) (lf 900825490804703286) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357961242) (lf 8707529810309797806088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204256956) (lf 91265639432228) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10805715081) (lf 9150449830861283524624) (lf 10805715081) (lf 10805715081)) (node (lf 1423205656064114716) (lf 9298239982621621616704) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449944167) (lf 7453376393276635529224) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 129749620588580) (lf 3375389) (lf 3375389))) (node (node (lf 51129237069837) (lf 136352864600088) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093634) (lf 1135039055815114836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 9002812825677532119052) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 9003074050948594499626) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483101701) (lf 13691805720) (lf 972880880585080892) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 131953878499386) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135158293) (lf 108858027245638) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 828743701471100948) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13624500363) (lf 117660831105108) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 1116992771199762486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 7231871349203642138632) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 972875381952888868) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 9150548910053085855760) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 131954818023508) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098148) (lf 8707836055084459556872) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162407) (lf 7231970444888118886438) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 1117010363385823256) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175256455500754599946) (lf 909801897895477256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 8707709956493916209164) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277145) (lf 97863514947634) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006706695) (lf 13087801408) (lf 945863680062013508) (lf 1006706695)) (node (lf 11745452175) (lf 14631370842) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 1098997064119607384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 882786897804951572) (lf 16980599003) (lf 16980599003))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1405189058262908952) (lf 112163609378880) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942115) (lf 7453286321284087955464) (lf 942115) (lf 942115)) (node (lf 17249018097) (lf 909830483788398628) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838921751) (lf 1638424) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 117661435084884) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 8707755006783841157158) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 819740899725983772) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 972854491702034444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 945832893736435724) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 882806688208945208) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 107214061338670) (lf 108858631225414) (lf 7305658333200028598407)) (node (lf 1466419) (lf 14362001492) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 630578721601978376) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658288700) (lf 972858890352525332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745222795) (lf 117657408552976) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 8043708263219759530048) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 7231970428395444469768) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 108858631045156) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1080963973643681816) (lf 1269787) (lf 1269787)) (node (lf 1026932878649893058) (lf 1135020364117213262) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127590605) (lf 6567788564747913576460) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 7969822195638356869162) (lf 3342661) (lf 3342661))) (node (node (lf 12953329821) (lf 981894680399265820) (lf 12953329821) (lf 12953329821)) (node (lf 130855776895174) (lf 107758515421220) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712114405) (lf 828743699055018004) (lf 16712114405) (lf 16712114405)) (node (lf 3195253) (lf 7969939296925250109496) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 972878680756518968) (lf 90117)) (node (lf 303139) (lf 963882480913006620) (lf 303139) (lf 303139)) (node (lf 7583948817) (lf 6376095780) (lf 7583948817) (lf 7583948817)) (node (lf 8121147447) (lf 945837291111481364) (lf 8121147447) (lf 8121147447))) (node (node (lf 1188959098322862084) (lf 864793393975787578) (lf 9003074066341757288518) (lf 1188959098322862084)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486510616) (lf 6272559592575707807752) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 139105067245757) (lf 1098959680724238356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7600842263877932630150) (lf 7084369458605781860368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 981890277923520576) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 846751502910849032) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1062960569982205988) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 112163071459352) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 747674510131773452) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293511) (lf 846770195413827626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3506559) (lf 7969885255928744820796) (lf 1335431)) (node (lf 11745419399) (lf 13423263798) (lf 11745419399) (lf 11745419399)) (node (lf 1089990970752647314) (lf 891820484734795844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 6936741465019331723284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5033287691) (lf 113263389466702) (lf 9003074072938827055186) (lf 5033287691)) (node (lf 16443187349) (lf 8855301946572114755638) (lf 16443187349) (lf 16443187349)) (node (lf 120410617757850) (lf 846751500763168776) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007711) (lf 828755793682972708) (lf 1007711) (lf 1007711))) (node (node (lf 3422724115) (lf 1080973871396290576) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 131955087179888) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 7969903241739952013320) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 7231889380094826070054) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569877) (lf 138552156323864) (lf 51131384569877) (lf 51131384569877)) (node (lf 119310502125765) (lf 9150666042126304673878) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855513644349823500462) (lf 7748461250260765179916) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 9002839868166017318962) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 1062952873401057340) (lf 2483200005)) (node (lf 129205167022219) (lf 113262583201856) (lf 129205167022219) (lf 129205167022219)) (node (lf 48933972254741) (lf 111057050501194) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 7305757411287486660628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206973497100812292) (lf 1135026965952036954) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135801968320663) (lf 9150666024534118629430) (lf 135801968320663) (lf 135801968320663)) (node (lf 1769632) (lf 9002758780282980319240) (lf 1769632) (lf 1769632)) (node (lf 2105473) (lf 846777889042399268) (lf 2105473) (lf 2105473))) (node (node (lf 10182728842672787832836) (lf 10469212184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705601592) (lf 1135024767264325718) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 8707709970787567370278) (lf 3195179) (lf 3195179))) (node (node (lf 846763051944411276) (lf 102265050841116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129206509478091) (lf 74773770788872) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679219) (lf 882782499758440460) (lf 7852679219) (lf 7852679219)) (node (lf 3178845) (lf 7305757431078695960632) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764917767) (lf 13825761358) (lf 972885278631592004) (lf 4764917767)) (node (lf 131403384971431) (lf 1671252) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 134148204068959) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 918820095555379332) (lf 702640712344371216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622839) (lf 1080973874617516096) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 9002812823478508863496) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1062952873400696868) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 14630469656) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 1080981572004216918) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 828739301008506892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 8707836071577133973542) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 9150422815860589019164) (lf 1237135) (lf 1237135)) (node (lf 130305886871693) (lf 1098955282677751820) (lf 130305886871693) (lf 130305886871693)) (node (lf 112434676557187077582389332) (lf 8707836057283482812428) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3178861) (lf 7969885253729721565240) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 90119) (lf 3539321) (lf 101162049830968) (lf 90119)) (node (lf 1368227) (lf 8855364982673246896156) (lf 1368227) (lf 1368227)) (node (lf 22549495824) (lf 134148203995172) (lf 22549495824) (lf 22549495824)) (node (lf 16712130791) (lf 1062930883167944724) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731907719) (lf 981891933633462330) (lf 111057654480970) (lf 9731907719)) (node (lf 16308920467) (lf 136354072559706) (lf 16308920467) (lf 16308920467)) (node (lf 136903762043081) (lf 7231790284410349322248) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653501) (lf 801731996492808228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140957193) (lf 7084387473004291375120) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150619963546) (lf 8043744292016778559552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 1062964968028782628) (lf 3195157) (lf 3195157))) (node (node (lf 12550627475) (lf 1080969471201902616) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 9298239990318203011150) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960495) (lf 7305676342096147333132) (lf 7449960495) (lf 7449960495)) (node (lf 3244363) (lf 909820589391822890) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 112163273441296) (lf 9002902924058358759484) (lf 1597579)) (node (lf 15503515783) (lf 136351656640566) (lf 15503515783) (lf 15503515783)) (node (lf 64327403610195) (lf 107758515617860) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943320) (lf 9002812830075578630164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403029131) (lf 131955086876784) (lf 1062968266563846232) (lf 10403029131)) (node (lf 134152768077972) (lf 1117002670965456950) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605909) (lf 945830694041714696) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 1062942977795899428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094675) (lf 1080976070419546128) (lf 10403094675) (lf 10403094675)) (node (lf 16980091037) (lf 963883583377424462) (lf 16980091037) (lf 16980091037)) (node (lf 1108016365720617126) (lf 9002920909869565952008) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522847) (lf 9002812839971183280166) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280076) (lf 1080977167783411736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118760746303684) (lf 129755190755423) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211049) (lf 8707691942095406694412) (lf 7584211049) (lf 7584211049)) (node (lf 3408215) (lf 8707746006181656166450) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000343173) (lf 963877533110681628) (lf 8707755023276515573828) (lf 10000343173)) (node (lf 1053944578863022218) (lf 131954281152576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045589) (lf 115455097012306) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180837560) (lf 846758099980615700) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86321394720907) (lf 837748699420622864) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 7453250292487068925960) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 972878680487821348) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046451145187332) (lf 927827290380009496) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953559225) (lf 1117024662405972080) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 6789068428839538032652) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 7969876236634862157862) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 113260167282716) (lf 221207) (lf 221207)) (node (lf 129206375243915) (lf 76972189581324) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577896691) (lf 891789698207891468) (lf 16577896691) (lf 16577896691)) (node (lf 3293533) (lf 846777891995222072) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 1098986069003305028) (lf 11208302727)) (node (lf 1433745) (lf 16644669560) (lf 1433745) (lf 1433745)) (node (lf 1108004270019068102) (lf 6124949611188743929864) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 70926889558125) (lf 9002920916466635718676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5301723147) (lf 9297861653864642740240) (lf 5301723147) (lf 5301723147)) (node (lf 1531963) (lf 112163071623232) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 7453313342881852227592) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 972885277557686308) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846101) (lf 864791188308672536) (lf 48932092846101) (lf 48932092846101)) (node (lf 1459221259480481796) (lf 1117024662674407536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868452) (lf 909804095509135372) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522881) (lf 1098969576328888358) (lf 3522881) (lf 3522881))) (node (node (lf 2214830105) (lf 864776895999770652) (lf 2214830105) (lf 2214830105)) (node (lf 1062962225558880396) (lf 972858889748545556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936101522781798484) (lf 1098955282677727244) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3309933) (lf 9002902921859335503928) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1098979471933636664) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 1116978477548601372) (lf 160535408844834) (lf 160535408844834)) (node (lf 102158438020456222141603906) (lf 972870984376451114) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 7231871355800711905300) (lf 16577880247) (lf 16577880247))) (node (node (lf 13490069641) (lf 963875884313002048) (lf 9003074068540780544074) (lf 13490069641)) (node (lf 12685090995) (lf 819750795330633774) (lf 12685090995) (lf 12685090995)) (node (lf 51133398278219) (lf 7969660047360073564168) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 891803990382395428) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88520417976457) (lf 7896071233846752313360) (lf 88520417976457) (lf 88520417976457)) (node (lf 68723839311931) (lf 8855419045659984740416) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 882780300735184904) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 1062968266563715108) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 13422460952) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 1080983764853276756) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 7231925394598193938444) (lf 16175194343) (lf 16175194343)) (node (lf 3211601) (lf 93465468436522) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 107215269134360) (lf 7969939299124273365052) (lf 1089541)) (node (lf 1515657) (lf 13691732026) (lf 1515657) (lf 1515657)) (node (lf 51132995624981) (lf 1098986069003329604) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554777) (lf 7453313349478921994260) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13624270987) (lf 113262784577614) (lf 134148204068956) (lf 13624270987)) (node (lf 31339772796967) (lf 1135019268498227254) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846287716436) (lf 1062924286098178056) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105535) (lf 891810587452260388) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 1116971880478834704) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 1135020369217814606) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 9002956938666584981512) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260709) (lf 7969822193439333613606) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 136347495596056) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746287240) (lf 74773166325768) (lf 118760746287240) (lf 118760746287240)) (node (lf 13577380161132323242088) (lf 7748479264659274694668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178841) (lf 9002920932959310135346) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 12215148598) (lf 909834883848290372) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 13826064462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 118753631895640) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 7748515297854340235284) (lf 8255135803) (lf 8255135803))) (node (node (lf 112709673787525) (lf 981863889643962384) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524816023607) (lf 9150566947541339553850) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 9002776794681489833992) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 1098979471933243428) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 12214255640) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545760) (lf 1080977173957705806) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943819) (lf 7748299120674179547148) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 9002893904764476096550) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 131951865233436) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314768011) (lf 891789698409218060) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 909804096717406220) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 7453367412465659838520) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 945864779573641286) (lf 11208417415)) (node (lf 1974465) (lf 119860592590926) (lf 1974465) (lf 1974465)) (node (lf 1108003719927611542) (lf 7305541231908302716936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68726792364093) (lf 8707809040083765051412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956871) (lf 13422952464) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 1135019269169315904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 828737105206640648) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 1098986069003108388) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252196339615170568) (lf 100061195714584) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 112713432342661) (lf 981897974504915022) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104396091621) (lf 76972793561100) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 9002812842170206535722) (lf 3227973) (lf 3227973))) (node (node (lf 4362346521) (lf 112163609083932) (lf 4362346521) (lf 4362346521)) (node (lf 5302214727) (lf 1098983322371915796) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 747678904554389524) (lf 16980549875) (lf 16980549875)) (node (lf 3482023) (lf 909828286778523704) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 882808888037507132) (lf 1335429)) (node (lf 1368103) (lf 9298275991627431346204) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 1098983324385181746) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 747678908178284564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812045835) (lf 13691846851) (lf 1062964968028864594) (lf 1812045835)) (node (lf 16443220147) (lf 918839889314185270) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357895706) (lf 9002677715489687502856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 91266444738596) (lf 1056891) (lf 1056891))) (node (node (lf 720655664502898824) (lf 9298023783451228373008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1423205656265465884) (lf 9298276011418640646208) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274567) (lf 891787499184635912) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 134148203970596) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 138551887888408) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 1135043453861691476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943791) (lf 6936804511016068513804) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 6936804531906789441586) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 13086916632) (lf 8707836083671761879100) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 136351925076026) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133264076869) (lf 1062958370959122502) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283577) (lf 828743702276407316) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7453250302387237781643) (lf 119859854393428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1135007169977679926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 7748380183268449107976) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 97862709297188) (lf 2023663) (lf 2023663))) (node (node (lf 7748434236364146507923) (lf 9298122862643030704144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 136352864600148) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 9002983960264349253640) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 7305757421183091310630) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 1117024657037197336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 945830694914506760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 9002857861673805905932) (lf 1990771) (lf 1990771)) (node (lf 3293529) (lf 1062947375842918450) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1543577607) (lf 1638563) (lf 945863680867319876) (lf 1543577607)) (node (lf 16040452267) (lf 16107765872) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038389123694614) (lf 6980100188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980598971) (lf 8707745989688981749780) (lf 16980598971) (lf 16980598971))) (node (node (lf 7526974222789667537028) (lf 6715317483540607893520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1405189058732695576) (lf 927851487286640704) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 106994141370981130044981282) (lf 7969795155348894924808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105593) (lf 945859281344233508) (lf 2105593) (lf 2105593))) (node (node (lf 12282159251) (lf 1671192) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 119860458373204) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 9002902911963730853926) (lf 3440955) (lf 3440955))) (node (node (lf 1564833) (lf 9150404801462079504412) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 76972190040076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 945832894541742092) (lf 16309182643) (lf 16309182643)) (node (lf 3228009) (lf 882806689014251576) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 878307492667850806) (lf 1062958370959097926) (lf 1122313)) (node (lf 32439284424723) (lf 14630469716) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882073) (lf 8707493781512778776584) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 8707836061681529323540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706443) (lf 119856431841296) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393267) (lf 8855365002464456196160) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315726437) (lf 7305757404690416893960) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 1062958370958917668) (lf 3227913) (lf 3227913))) (node (node (lf 3959660571) (lf 1116992771199516696) (lf 3959660571) (lf 3959660571)) (node (lf 918844288368394372) (lf 8043744299713359953998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9298240007368016167116) (lf 6936723446222775697420) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162439) (lf 828755796904312874) (lf 3162439) (lf 3162439))) (node (node (lf 1319069) (lf 1080973872201596956) (lf 1319069) (lf 1319069)) (node (lf 113813011087502) (lf 108858027065380) (lf 113813011087502) (lf 113813011087502)) (node (lf 16980549861) (lf 846758097832935444) (lf 16980549861) (lf 16980549861)) (node (lf 3277173) (lf 945857082992246840) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 972878681561825336) (lf 155653)) (node (lf 319523) (lf 927827290783072284) (lf 319523) (lf 319523)) (node (lf 22549495886) (lf 6980100132) (lf 22549495886) (lf 22549495886)) (node (lf 7986798679) (lf 972858889278357524) (lf 7986798679) (lf 7986798679))) (node (node (lf 1188963496369373188) (lf 112163273785402) (lf 945866978596896842) (lf 1188963496369373188)) (node (lf 16308953267) (lf 136353804124246) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248486494232) (lf 6567707497755597504520) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 139105067180221) (lf 1062930883168501780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1187857) (lf 7896026197850478526480) (lf 1187857) (lf 1187857)) (node (lf 7010609527555859234970) (lf 1080969471202066496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 846751503716155400) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 1098989367538040868) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 927847081589604376) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 9150566958536455831630) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135039063399366860) (lf 747674510937079820) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3342663) (lf 882798992432857130) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 1335363) (lf 891816086486958140) (lf 1597575)) (node (lf 15503581351) (lf 12214501430) (lf 15503581351) (lf 15503581351)) (node (lf 8929206034056095482002) (lf 909834883244310596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 765693307493105684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2885902347) (lf 13691805780) (lf 118754235875416) (lf 2885902347)) (node (lf 16443220117) (lf 9150449851752004452406) (lf 16443220117) (lf 16443220117)) (node (lf 137453652033690) (lf 882780298319003656) (lf 137453652033690) (lf 137453652033690)) (node (lf 974959) (lf 846770192460890148) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 1135017066924834832) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 136353133691000) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 909801897694150664) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 765703203097755686) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569869) (lf 113255335444504) (lf 51131384569869) (lf 51131384569869)) (node (lf 110514274869385) (lf 9298239994716249522262) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 7969822179145682452492) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 7969840214434912895026) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630683653) (lf 878301993364799516) (lf 1098981670956892220) (lf 4630683653)) (node (lf 837765199679471754) (lf 12885590080) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610133) (lf 111057654505546) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445854497302812229816) (lf 7453331363877431509012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1206980094371930122) (lf 702640708586242064) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7010591510958326464662) (lf 7600923351756606799930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17181638816) (lf 6789167505832317108232) (lf 17181638816) (lf 17181638816)) (node (lf 8658067577) (lf 882806686598234148) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182981046451145187346) (lf 819740897712504856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 96718788228421268288241696) (lf 1080983770759037018) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 1098953083654569992) (lf 7449960523) (lf 7449960523)) (node (lf 3244331) (lf 9002857875967457067046) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413179532) (lf 105563585773596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 113813212455051) (lf 1062924286098661384) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255332435) (lf 8707745985290935238668) (lf 8255332435) (lf 8255332435)) (node (lf 3195229) (lf 7453331383668640809016) (lf 3195229) (lf 3195229)))) (node (node (node (lf 4765048839) (lf 1335380) (lf 8707836088069808390212) (lf 4765048839)) (node (lf 131403384971407) (lf 14362968150) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 1099008059235991647) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 7748542319452104507412) (lf 16846119099) (lf 16846119099))) (node (node (lf 1171471) (lf 7895909104260166680592) (lf 1171471) (lf 1171471)) (node (lf 1581241) (lf 1117002671636545600) (lf 1581241) (lf 1581241)) (node (lf 1876131) (lf 6936804508817045258248) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1098981670956531748) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 16107044888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 1117010369023246422) (lf 1613893) (lf 1613893)) (node (lf 1639371844329750628) (lf 846753699786424332) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408193) (lf 9002983976757023670310) (lf 3408193) (lf 3408193))) (node (node (lf 1564815) (lf 900825489059872796) (lf 1564815) (lf 1564815)) (node (lf 130305886822541) (lf 81370236092436) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936103172250681444) (lf 9002983962463372509196) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3195245) (lf 891813887463702584) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 1062950674377703480) (lf 155655)) (node (lf 1400995) (lf 9150512887853136592924) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 1062940778773078054) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1098959680723779604) (lf 16712130775) (lf 16712130775))) (node (node (lf 13490004103) (lf 1135014320964337722) (lf 1098989367538188362) (lf 13490004103)) (node (lf 102816619585683) (lf 136355548954736) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885001) (lf 7305577260705321746440) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 828753594659684388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214731785) (lf 9297996761853464100880) (lf 2214731785) (lf 2214731785)) (node (lf 9224227823600260169882) (lf 8855401031261475225664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 7748515291257270468616) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1098993765584617508) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1135012667535654936) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 9298276019115222040654) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 765688908641288204) (lf 7449731119) (lf 7449731119)) (node (lf 3260747) (lf 909820590197129258) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335443) (lf 107212852920344) (lf 909830484996472892) (lf 1335443)) (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369429) (lf 107759119622212) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950943288) (lf 6936804515414115024916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476770955) (lf 136353133650040) (lf 1098997064119681112) (lf 11476770955)) (node (lf 134153036513428) (lf 1135017069474971702) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398294557) (lf 972852292208590856) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 828760191729549348) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 1117004867438575632) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898730652) (lf 981897981886939214) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642343) (lf 945830694713180168) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 6936804525309719674918) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 1117005965339246616) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514207752328) (lf 134153237332063) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584194665) (lf 9002839847275296391180) (lf 7584194665) (lf 7584194665)) (node (lf 3424599) (lf 9002893911361545863218) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 981891931620196380) (lf 9002902928456405270596) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 136352327729216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 115455701016658) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 846758100785922068) (lf 2056315) (lf 2056315))) (node (node (lf 112709673787531) (lf 864770297587499024) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653868811560468630) (lf 9298086856935755857978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 765686709618032648) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 101161244229668) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537312403) (lf 85767544340504) (lf 10537312403) (lf 10537312403)) (node (lf 12953559201) (lf 1135043458961997944) (lf 12953559201) (lf 12953559201)) (node (lf 16846266603) (lf 6936642381429482881036) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 882796792604295206) (lf 3162419) (lf 3162419))) (node (node (lf 516123) (lf 10469670940) (lf 516123) (lf 516123)) (node (lf 129207314800843) (lf 747674510333100044) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 891789699013197836) (lf 16846332147) (lf 16846332147)) (node (lf 3342685) (lf 8707709980683172020280) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 1062957271447568452) (lf 13355786375)) (node (lf 1974447) (lf 16913105020) (lf 1974447) (lf 1974447)) (node (lf 972895731106496662) (lf 6789032397843495747592) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727329366109) (lf 7969939277134040809492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301723143) (lf 95667175669776) (lf 5301723143) (lf 5301723143)) (node (lf 33539064487979) (lf 963882483328925760) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 7748461248061741924360) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 107758314094628) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 109963377033240) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953940565910645915652) (lf 1135039061183922288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 945832893064970252) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 1062940778773151782) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 8855301932278463594524) (lf 2214830097) (lf 2214830097)) (node (lf 129756131049612) (lf 81370236551188) (lf 129756131049612) (lf 129756131049612)) (node (lf 13724936103172250566740) (lf 1062926485121990668) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3342701) (lf 7748542339243313807416) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 9003074058645175894072) (lf 1106053)) (node (lf 1315106069256880132) (lf 1134992876326518812) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438002440724053245970) (lf 93464864456746) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 7305658332095684329492) (lf 16577781975) (lf 16577781975))) (node (node (lf 900799099506311300) (lf 963877535526600768) (lf 972892974407680082) (lf 900799099506311300)) (node (lf 12416606357) (lf 864786791604420654) (lf 12416606357) (lf 12416606357)) (node (lf 67626072694859) (lf 666607517815701512) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910140) (lf 909818389160312868) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 9731940489) (lf 8043645186436697161744) (lf 9731940489) (lf 9731940489)) (node (lf 68723570860061) (lf 9150566950839874437184) (lf 68723570860061) (lf 68723570860061)) (node (lf 134156258156740) (lf 8707745983091911983112) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 1098997064119549988) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 117661166649368) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1117012562409111636) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 801717706465624076) (lf 16175194319) (lf 16175194319)) (node (lf 3244369) (lf 1062942977796407338) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 13423370264) (lf 945859282820808764) (lf 872488965)) (node (lf 12349390984) (lf 113262180548666) (lf 12349390984) (lf 12349390984)) (node (lf 64327135158341) (lf 909835982755938374) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 7748461254658811691028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476885643) (lf 981897981551394894) (lf 1099008059235991644) (lf 11476885643)) (node (lf 65424633159703) (lf 927841584434233398) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567303803656110108) (lf 1098953083654012936) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056439) (lf 909824986230177828) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1134986279256752144) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 117661166649428) (lf 516143) (lf 516143)) (node (lf 1621361843598311524) (lf 972852292477452296) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309861) (lf 828753597881057318) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638229) (lf 138546787287064) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 846753701934104588) (lf 16175194349) (lf 16175194349)) (node (lf 3211609) (lf 972875383026942002) (lf 3211609) (lf 3211609)))) (node (node (node (lf 882786900221427845) (lf 12483584058) (lf 9002920942854914785348) (lf 882786900221427845)) (node (lf 11142328850567594819598) (lf 1638484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 118754235899992) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599027) (lf 7969876226739257507860) (lf 16980599027) (lf 16980599027))) (node (node (lf 112710479126669) (lf 1116971880478343184) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524279136281) (lf 9298239979323086733370) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 6789203534629336137736) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 882808885621522468) (lf 2105597) (lf 2105597))) (node (node (lf 3691192343) (lf 12482723864) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 1117005970976735310) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 666609716838957068) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 7453376409769309945894) (lf 3277113) (lf 3277113))) (node (node (lf 1319067) (lf 136349911810076) (lf 1319067) (lf 1319067)) (node (lf 8634058124478226456770) (lf 909804096918732812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 909804097522712588) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 7748515317645549535288) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 9002956972751445442630) (lf 13355901063)) (node (lf 1974417) (lf 136353267253326) (lf 1974417) (lf 1974417)) (node (lf 1777753) (lf 7453115184498247565320) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 9002956945263654748180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745239183) (lf 13691387920) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 927847081992372288) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 909835981346619428) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210760) (lf 963870381587218456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125907571875973) (lf 1080977167783460942) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507057823949) (lf 1062926485121433612) (lf 132507057823949) (lf 132507057823949)) (node (lf 3260741) (lf 6936804527508742930474) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 927851484870721564) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 1098959680724262932) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 765693303332306964) (lf 139104933028069) (lf 139104933028069)) (node (lf 3506545) (lf 8707773031077955321912) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 8707746011679214305340) (lf 1597573)) (node (lf 10847144907794593103878) (lf 11677630510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 972882535221231672) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 8707610881700160389140) (lf 2039929) (lf 2039929))) (node (node (lf 2885787659) (lf 13423370324) (lf 1098993765584699474) (lf 2885787659)) (node (lf 16443138197) (lf 7600923349557583544374) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 747672307484622856) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 1062940778772611108) (lf 1056887) (lf 1056887))) (node (node (lf 1204243) (lf 112163608985616) (lf 1204243) (lf 1204243)) (node (lf 12953559227) (lf 113263389507662) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 891787499989942280) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 129749620686884) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521677) (lf 113263388508184) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486430125394151096454) (lf 8855419057754612645974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 7969822200036403380274) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409392645) (lf 136352529055768) (lf 9002983988851651575868) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 138550948364346) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672078421) (lf 1098987168514957382) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641107641) (lf 8707691946493453205524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1155085) (lf 138551552344148) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 8043744286519220420662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 747672311108517896) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 97863514603556) (lf 2023615) (lf 2023615))) (node (node (lf 1220629) (lf 9150566924451595370512) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 138551887888468) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 74773770764296) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 7969840207837843128358) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 1135039055815114776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519691862294538) (lf 972852292678778888) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986913395) (lf 7305793435686459179020) (lf 7986913395) (lf 7986913395)) (node (lf 3342681) (lf 1098976173398753330) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617319431) (lf 1638595) (lf 8707809066472044118084) (lf 2617319431)) (node (lf 11745419407) (lf 16644636792) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 129749620613212) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 918813498284261508) (lf 6862891436130552741904) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953526455) (lf 109964048367680) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 801715506637062152) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 972880879511109668) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429642899) (lf 13825064984) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 131955086458964) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 747674506507878412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 909818390368567334) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 7600896313666168111132) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 76972794044428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 8707809035685718540300) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260777) (lf 8707746009480191049784) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13745036271623) (lf 112163273752630) (lf 1098987168514932806) (lf 13745036271623)) (node (lf 11289920813158002606098) (lf 16107044948) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426865689) (lf 9002641686692668473352) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852565098911132447113276) (lf 9002983966861419020308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745222791) (lf 131951059927056) (lf 11745222791) (lf 11745222791)) (node (lf 103916399583387) (lf 9150512907644345892928) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 7453331357280361742344) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 1098987168514752548) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 864793387331960856) (lf 6107144219) (lf 6107144219)) (node (lf 8412634141899923931268) (lf 8855401038958056620110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135039063399416036) (lf 7231871351402665394188) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211591) (lf 8707691958588081111082) (lf 3211591) (lf 3211591))) (node (node (lf 12953329809) (lf 1135017067730141212) (lf 12953329809) (lf 12953329809)) (node (lf 130855776895118) (lf 111057050353700) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135043461982863588) (lf 882786895388770324) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3309941) (lf 945857083797553208) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 8707836081472738623544) (lf 286725)) (node (lf 352291) (lf 7896134290838605381660) (lf 352291) (lf 352291)) (node (lf 22549217296) (lf 129749620351012) (lf 22549217296) (lf 22549217296)) (node (lf 7986667575) (lf 81370034765844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1188963496839159814) (lf 927848738104918074) (lf 9002956974950468698186) (lf 1188963496839159814)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 6789068426640514777096) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719085) (lf 1098959680724336660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1140973581) (lf 9150404794865009737744) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150620029098) (lf 1116998268757901376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 8707709954294892953608) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 115454895603748) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 963875879145439256) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106338197510) (lf 9298140911126400680014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 8707610877302113878028) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 8707746001783609655338) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 10939924496) (lf 891816087292264508) (lf 1204363)) (node (lf 12282290311) (lf 117659958689846) (lf 12282290311) (lf 12282290311)) (node (lf 51133264076883) (lf 945863680263340100) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 9002776801278559600660) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5033517067) (lf 117661435977814) (lf 1062968266563747928) (lf 5033517067)) (node (lf 103366442500244) (lf 963880283634581558) (lf 103366442500244) (lf 103366442500244)) (node (lf 137453651968154) (lf 891787497707962376) (lf 137453651968154) (lf 137453651968154)) (node (lf 974943) (lf 891806189405683748) (lf 974943) (lf 974943))) (node (node (lf 5570453523) (lf 112159850397712) (lf 5570453523) (lf 5570453523)) (node (lf 12953559197) (lf 138552156946556) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 909801898499457032) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 7231925408891845099558) (lf 3473695) (lf 3473695))) (node (node (lf 85835946946058649289785356) (lf 963883575726948376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 119310502125705) (lf 9298276037806919712880) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856946281) (lf 828739303424589836) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 846774593460338738) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630814725) (lf 112163273539612) (lf 891820484533469252) (lf 4630814725)) (node (lf 1053944579064422562) (lf 117660629778496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045637) (lf 1062960569982378058) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521802424) (lf 7748479269057321205780) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1206980094170578948) (lf 9663873040) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651925158) (lf 864793388674187322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2097312) (lf 6936741458422261956616) (lf 2097312) (lf 2097312)) (node (lf 8658067569) (lf 891813885987192868) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182981044251920580612) (lf 837755296490422296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11806492703664705601568) (lf 1117012567778066522) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 9003074032256896827400) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 7305793449980110340134) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 13423050780) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 1098953083654496264) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255332403) (lf 9002893890470824935436) (lf 8255332403) (lf 8255332403)) (node (lf 3244381) (lf 7969840217733447778360) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9597689991) (lf 1597524) (lf 9002983993249698086980) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 14631403610) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 5460866824533992112136) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 909808495569223700) (lf 2072701) (lf 2072701))) (node (node (lf 3154255887) (lf 8043483056850111528976) (lf 3154255887) (lf 3154255887)) (node (lf 16711688377) (lf 1135017070146060352) (lf 16711688377) (lf 16711688377)) (node (lf 1925351) (lf 7231952413996934955016) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 891820483057057828) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 16643981336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459221260487139394) (lf 1135024767532761174) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441600868458) (lf 882782497342259212) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440961) (lf 91266445180966) (lf 3440961) (lf 3440961))) (node (node (lf 855771900466610318) (lf 918839887569354780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 129756131049668) (lf 882786897200971796) (lf 129756131049668) (lf 129756131049668)) (node (lf 13724936103172250681428) (lf 76972794019852) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3244397) (lf 891813888269008952) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 1098979471933538360) (lf 286727)) (node (lf 1466531) (lf 963856087936303132) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 1098969576328912934) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 6789149498030877360148) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731907717) (lf 112163273834560) (lf 1062960569982451786) (lf 9731907717)) (node (lf 133603213631667) (lf 138554572243056) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221000) (lf 7453151213295266594824) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153060609606975724) (lf 846767993437601828) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9731956877) (lf 900825488254566416) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 9150548936441364922432) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 7969876220142187741192) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 118753430536228) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 13691846680) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 981902372551442516) (lf 113812943986823) (lf 113812943986823)) (node (lf 110620845065368920025317422) (lf 765688909446594572) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342667) (lf 9002920928561263624234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 1335320) (lf 909830485801779260) (lf 1597587)) (node (lf 1515687) (lf 105565599039546) (lf 1515687) (lf 1515687)) (node (lf 51132995625029) (lf 1062957271447273535) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 7231952420594004721684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624254603) (lf 138552156905596) (lf 9003074076237361938520) (lf 13624254603)) (node (lf 134153036562580) (lf 112162400534582) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725718605853) (lf 74772964999176) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 846774590507466788) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 7896134284241535614992) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 1080977173689270350) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 945830695518486536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 7231952430489609371686) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186389) (lf 1135020364117164056) (lf 103914386186389) (lf 103914386186389)) (node (lf 972888033719779464) (lf 630578720997998600) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8657969261) (lf 7231970430594467725324) (lf 8657969261) (lf 8657969261)) (node (lf 3490135) (lf 9002902918560800620594) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 7748542345840383574084) (lf 10000375941)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1062964968028889170) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8707709960891962720276) (lf 8389615707) (lf 8389615707))) (node (node (lf 112710479093899) (lf 79170474541072) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515577) (lf 1135009369000935482) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 765686710423339016) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 101162049536036) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312389) (lf 1116978477548142616) (lf 10537312389) (lf 10537312389)) (node (lf 17248559293) (lf 113263388557390) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 7231790286609372577804) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 882796793409601574) (lf 3359031) (lf 3359031))) (node (node (lf 778267) (lf 117658213859356) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 765688908842614796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 8707754992490189996044) (lf 16443662547) (lf 16443662547)) (node (lf 3318163) (lf 9002857885863061717048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 1098986069003403332) (lf 11208351879)) (node (lf 16174817455) (lf 13825114190) (lf 16174817455) (lf 16174817455)) (node (lf 1108004270019068054) (lf 6936606350433440595976) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366077) (lf 945837291782946836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5301985295) (lf 100065222246416) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487963) (lf 1080976073640771648) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925315) (lf 7969822176946659196936) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 107759119400996) (lf 3293443) (lf 3293443))) (node (node (lf 84626873552489231146975240) (lf 112162400288792) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953940565910645915652) (lf 1135043459230433400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057873101) (lf 972854491231846412) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178821) (lf 1098969576328986662) (lf 3178821) (lf 3178821))) (node (node (lf 4362346525) (lf 9150449837458353291292) (lf 4362346525) (lf 4362346525)) (node (lf 129756131000460) (lf 81370840555540) (lf 129756131000460) (lf 129756131000460)) (node (lf 139104933028083) (lf 1098955282677825548) (lf 139104933028083) (lf 139104933028083)) (node (lf 3211631) (lf 7969903268128231079992) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 7748515319844572790844) (lf 1138821)) (node (lf 1315106069256880132) (lf 8043744272225569259548) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020455122562727954) (lf 1062942977796333610) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 7748380189865518874644) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 1080971125838446656) (lf 9002984000946279481426) (lf 1138699)) (node (lf 16443187379) (lf 8043618185729653817398) (lf 16443187379) (lf 16443187379)) (node (lf 67626072694811) (lf 666607518621007880) (lf 67626072694811) (lf 67626072694811)) (node (lf 1139548161054703804) (lf 972868784883023908) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805715085) (lf 8855301925681393827856) (lf 10805715085) (lf 10805715085)) (node (lf 68723839311901) (lf 9150666030031676768320) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 9002893888271801679880) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 6980075556) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 119860189937688) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 1117024657037197396) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 8707664920497642422284) (lf 16175194287) (lf 16175194287)) (node (lf 3260753) (lf 1098971775352242218) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409359877) (lf 13691543576) (lf 9002956967253887303740) (lf 1409359877)) (node (lf 32438747488267) (lf 12482936890) (lf 32438747488267) (lf 32438747488267)) (node (lf 46734814781461) (lf 972886377539240006) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 7969822183543728963604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13624369291) (lf 1135020368882270286) (lf 1099008059235991656) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 9150512902146787754038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846287716380) (lf 6936723444023752441864) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056431) (lf 945853783786012708) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 8043744265628499492880) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 119860189937748) (lf 1581247) (lf 1581247)) (node (lf 1621361844068098150) (lf 972852293282758664) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326245) (lf 8707691956389057855526) (lf 3326245) (lf 3326245))) (node (node (lf 103914654638221) (lf 981902372551442456) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519692063694914) (lf 891787499385962504) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952557) (lf 846753702739410956) (lf 17248952557) (lf 17248952557)) (node (lf 3227993) (lf 9002983983354093436978) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1105927) (lf 12886237248) (lf 7969939303522319876164) (lf 1105927)) (node (lf 11745452199) (lf 14362935382) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1062968266563772504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 882786896999645204) (lf 16980599019) (lf 16980599019))) (node (node (lf 112710479093893) (lf 1134986279256260624) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023577) (lf 9298276008120105762874) (lf 66524816023577) (lf 66524816023577)) (node (lf 942147) (lf 7231925392399170682888) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 891816085010481188) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838675991) (lf 12885426200) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 1135020369486250062) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 666609717644263436) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 891803991859052582) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 138548935098396) (lf 1319063) (lf 1319063)) (node (lf 8043708269824413548682) (lf 945832893937762316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 9002920912068589207564) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 7969876246530466807864) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 112163273687086) (lf 9002983994349209714758) (lf 13356032135)) (node (lf 131954281660560) (lf 138552290541646) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882133) (lf 630578720796672008) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419772) (lf 972858889547218964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892722831) (lf 9664364560) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 7896134310629814681664) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 9002839845076273135624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 108857825738788) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107194376) (lf 981884780365135896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125907840311429) (lf 1117005965339295822) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104396091597) (lf 1098955282677268492) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293509) (lf 7231952432688632627242) (lf 3293509) (lf 3293509))) (node (node (lf 10805813393) (lf 109961632448540) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 93464864047140) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 801722100888141844) (lf 16980582645) (lf 16980582645)) (node (lf 3178869) (lf 9002920936257845018680) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 9002893916859104002108) (lf 1138823)) (node (lf 10847144912192639614982) (lf 131953073193006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 1062950674377728056) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393785) (lf 9002758786880050085908) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5033271307) (lf 117661167542358) (lf 1062964968028962898) (lf 5033271307)) (node (lf 12685090965) (lf 864791189650931766) (lf 12685090965) (lf 12685090965)) (node (lf 138003407790235) (lf 801715503818375176) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 1098969576328445988) (lf 1056879) (lf 1056879))) (node (node (lf 1543675923) (lf 109960827142160) (lf 1543675923) (lf 1543675923)) (node (lf 106115557187741) (lf 13691846740) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 9002902895471056437256) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 134148204068900) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 117661435084824) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 9150566962934502342742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 7305739392490930634764) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 828760194950823986) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483134469) (lf 10469269532) (lf 103361073086524) (lf 2483134469)) (node (lf 102816082649227) (lf 13423345728) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076821) (lf 945866978798223434) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956054201) (lf 9002839851673342902292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9887580933094851559428) (lf 981902379597906006) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 8855401025763917086774) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248755873) (lf 747672311913824264) (lf 17248755873) (lf 17248755873)) (node (lf 1958079) (lf 1062947375842476068) (lf 1958079) (lf 1958079))) (node (node (lf 46731190509587) (lf 9298140877041540218896) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 981902379933450326) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 1062924286098636808) (lf 8255283307) (lf 8255283307)) (node (lf 3326247) (lf 846767995585265702) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413228692) (lf 95667980976156) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385788735498) (lf 74772965220360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255348851) (lf 7748515293456293724172) (lf 8255348851) (lf 8255348851)) (node (lf 3391835) (lf 9003074055346641010738) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764803079) (lf 1671331) (lf 9002956971651933814852) (lf 4764803079)) (node (lf 16040452263) (lf 16913072252) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 134148203995228) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 7748524305053594992660) (lf 16846315707) (lf 16846315707))) (node (node (lf 918820095555379338) (lf 7084252365015470014480) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515703) (lf 963880284305670208) (lf 1515703) (lf 1515703)) (node (lf 1925349) (lf 801715507442368520) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 103360267517988) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 688152) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 136353133035604) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 765688905285795852) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 9002956955159259398182) (lf 3277117) (lf 3277117))) (node (node (lf 1269903) (lf 837755298235498524) (lf 1269903) (lf 1269903)) (node (lf 130305886871749) (lf 1062926485121654796) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157)) (node (lf 3309929) (lf 9002893914660080746552) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271621) (lf 107214598209590) (lf 1062958370959196230) (lf 13745036271621)) (node (lf 11289920815357025861650) (lf 16643981396) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549304248486510676) (lf 666607514057605128) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792886373586534460) (lf 81370840530964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13892706439) (lf 136349106503696) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 9298086860234290741312) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 7748479262460251439112) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 111056849027108) (lf 3326217) (lf 3326217))) (node (node (lf 3959644171) (lf 1135009369000722456) (lf 3959644171) (lf 3959644171)) (node (lf 1026930679425286276) (lf 9150548944137946316878) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152652) (lf 7305658327697637818380) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3227975) (lf 7231970447087142141994) (lf 3227975) (lf 3227975))) (node (node (lf 1319057) (lf 927853683893977116) (lf 1319057) (lf 1319057)) (node (lf 130855776862350) (lf 115455096930340) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023543) (lf 891794094777729044) (lf 2023543) (lf 2023543)) (node (lf 3342709) (lf 8707809059874974351416) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p34172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4940218439221645a638681468e1f1f3c387516786aa06848878ff922cb1de4388c7610e21458e6968d41086a34428b0d161089610cc69951619a5a10e46a0515f81ee0ff28aec3370dc208041a9515b8dc2131a2c4c589066a039c12951598d920d128abc3550a0a0daa8aac09d06f5454e281866f0ad145462838543040e027489d823b21d61cb28a5c6e12295453e0b681691c5d45360b48445028d1d36406874ca2970804264514981ee046a8a3d1470a16141c83851479de2140c77942bb86660aea8a2c64b0ee1450e01d836aa2830d7c0388101074144e60c4818507ad44ae0b080310306079a3a3c81d0e8d07960ed81e502351c6e409871a81c7195c32a84f681bf037c00b80e2a24302bc1ec473f82021cfa88fc0af07b5446e02790f50061444e329818105e5444619c86632013164436041c58672199436041c3838607540e24ff9889a048c0a442178a02085a7cec51f00ca0e223ecc2150df3020c376c72f0c97203c37c436fa00a0dbc67787d90dd9191e32586af0c8d1f6601c8eca8ddb448480484f90dda0d543ec4f338da61a3a376d121201213e437687d99fae144476587d9200d1ba639786e90f26102460ec10501b91f66801866d0b5a1dee10a87418ace1bc63f387308ddb447c3bb86f10e6a1bb239cd0f90ac11bb627c82151d951b960b884d98f52207438944d78cda15a21bdc0350216030a1b7d1212012139427184e109ba30741b7801f004e025c1bd84d309aa13642e085c31ff23e743768fd71d96135c7f780b9015e3de46d2803f22361cb437287390e8208f411882eb1e660a44158821f00ca3f8c1d2839f08d2119c16544d786de1bb47eb8511200e4484804837b0b823fe426b84d5012e009c27c84e309c2108c24885ad077a435c2b246ed86ca1bb4890851486f70dec80386ed89f2448480485111fae44443bb86f10e6a3b2c10187d9042d0dee765855f06de448427c82030a2a0dec1ac85410dda0e947f185ad0a36159426d87e3101a1f4a376c54122250dee7f7913d06de02bc6d2803f01723de42a1855f22421454101801f002e13e427184dd0a3a085439686e50fa6136c1ab8fe3074a0e741e2837a86df448480484f909ca138c3bd8ecb06de3f5c288804d200e00c489c8e37008645041188f3322561ccc37687fb227e400a8a0c5c10b863fe409c8f9ca27f19b422585eaa2734484804877b1d961394271836f1fae0134018812d1f3a170c27c8511200e084c0978ff9227210c4801513d84623cca109c203042544ee101803f043144e639986ed0ff617ac3369002a26f16b489ac5410ac944ce024811501b90dbe765804706aa080c890900909f20dbc0258e372266443a1b7cecb008e080c3bd9121201213e427284e300620dbc899c7770de21cd410b436f86aa443c1b78e37086a04bc7fc51318a8615923ecc5111d96011c7eb477b8ef601ac799820509f23b2c0238fd70a22401c3ec8212a25f0bf40f351258ee61f9e40087e68ef71dec8928eca822706dc08980d8a25b06dc0d881e6a24b01ac7998205224944ae10284f9042e3b2a3bdc02100ae01b47f1877b1fae1444803872d0dca1f4c3a0873900d63ccc102851b06ae0054890900909f21394270821f056244ac7bc854309b6170c7ce829105d608f404e80a71b4a3fbc08a83e101b91dee39a86f10eee1cb4372877b0a360d5c890900909f2138c270838906da113c21a84211ff144ae0368fe30a3601ac799872d0dca1ce402b8205043a093c27284df04911f6627c872f0dd21f640368fe32253146c893c5ad0a6544868908ecb0a263f5c023911aa24b13e410b51238e6a0852890c7350de21ddc76585131fae011c1aa911f89f20daa88ec6ed0ff617aa88dc4f90429446630c816305911e1e3c386e5222f1cb410a51158f0e20343b751138a22401c80284f909ba025c1ac85ad2226159486b83baa22700ac00f83f107e60e747f1511186aa0d9c2239002a21f1424022844d06dd443621c81250291442e2858218a21318640b1846e8e1b1ccc3f8870ca20f01441be510583420322404c7170fa22022881c659094943fe05680d88ad70d8487f45678ad613342b351018a8215a287fc55b01720f6287ec3e107be356287dc663060d43e62688532a1ef02b412b8248a1eb04ac09481e6a1db1474003853521d343b439c50dd8a3643a4872473f8b420ff234cc35d06f51a5e34b86ad0d310026004800321b91bd637a873ea1e71cf43c1c7cf0f05435686a8740a1e320343c3438186ba0e02877c6e50ef5001e00380010a3a0872876c80d0fad434e1ae90d2a1d720343a050e98f0614d437887dea1cf1df43c447a38dda1e8a872c0090002438e28d8386a1c314d486fc6e90fb11df6374877ca1bb15041dd50db8f1620043d050d986ba0dfa86bc78721ab20343f1473b901e1cea869c5130701434640687388e8b20043a245858a3a14d20b0c15d02c200c22c0c58509be1602867c15f02b600c2866c1890949432e1e083fc868f0cbc1a3408f8116023c01850c98416098412250c783ae07740e050c5830a06241ed50c3888e10bc800421584060852147c20b09d20a3c11650c1881e229a85fc6b30d5a061c18450bd80de01cc0f350b980a242e285dd0bb217a00d401c8d48a17b42ec63f803f18cd42ee01b803d008631a285cc3e10701) (ReplayFast.packedGroup 6 0x1a5288bc6e3222d476618b91d8a40b1aec13352038dbe131a900c551048d47fe28990d8a3fb1b248fdc3470cf719ec8fcc7f10ec947de36a91d6a3eb437c3f251f380a21a628f8c6d5234947be0ef9102a3db1cdc3bc51eb868a47a68a68174a3cf433c16551e58cca12a28f1c14102e14786303815908b1477e0c984a68ca7194c40c428d851a0b128eec51106f1476e0ab8174a3b31b241a351d783f6131a8eac189094d474e294839ea3a3077c08d449b82fa12bc327849aa39f141c8e591c38de215a28d2c1ff098d467e0c98665094d46760a081a8a2d70e2c1ff86bb08e1459e05780e0a2b31b8c3b7514d8e2e1da28a1c7a30ee944fe3278498a2170e841d65105816202e41fe50f780ce01a40f350e383a61f52804c50923853fe62ca85b890470e2c23848218cf2140c33d481f80721f6240ed1af2339206e01b914c902700f488248118a0644fa26bc50309ad060625c8180901f0cf48d2480d8cae4022403c20b233d095619a825490030cbc8ac47fb840645aa3f9c35522851f4602291668f9f0d5c87147c18086442a10bc203042d044e02481128edb01147fc4415841a43da108c20304210d26197834884a70cd41294239840e08e211ec207047908ee103823a877f0d641df438586ae0e121c4c35707110af619982bc843f081410f421d840a08721ddc35907750ae619982b8856f0ccc15b427f841209fa1a2c32f06890d0e197834286830cbc1a0436b86aa0daa1b3c35506cd0d6e1ad8414870f0d5c1c3441386b6104a24dc4b909351c963b687248ed71db43b541d38fa2074a38ec7d10e391d863e887c08e2f1f4438b40138ec2004a39bc7610e6d1c1e3b087068dff1d8437f46ef8f9e1bba3e5c7cf0f951eee3e787ba8f331f3c3cc47058f9e1c123d2c7cf0f491d263f987488f5b201c3d647f1902620423dfc8130f7d1d6640987588e57207439546f3903a1bca3d4c81d0f511d5e40e87568e9f20743a747ef8fe21fea3e4c7f10f911ee63f887b88ebf1fc43af47558fe21d523e3c8010f8d1e5640087948f1720043c5470390021c0a2c7c80f0b1d1ed640787b48f27203c3c944db901a136a371c80d0dc51e76406879c8d57207c35547d590461aaa3e9c8210d551cae40d86aa8b1f1fbc2c744db8fa6136a394c7d509b5074e39481d28e4f1c9c0e947258e56074a390c72503a51bce39081d280271bcc00946ef8dde004a375c6eb00251b9e37380128dc71b8c00942198406140c10c51cd80a60e02179c33105e50bd619882f4893312e424c44578976115a22dc4bb08b5115625d845488b312ec22c43b986b20ee21dec35907790ede1ac83b6882f0d6c20b51bd841a46f28d3c339234d0dfe1ae837ea32b08348ca5189867246228c7c363231d45b62a4916ca2730d8489c511f86c2447a887c355221d472e283913aa2270cc4889512186c244827cec3571f39441e1ae9106a1f70ce487d4267867a099a122c20d048909261068248848f083412350b986c242e21bec35d06f90de61ae837887bb0d841ee43d786c20f5a1eac36107a90b1e19d82c685970cec16542cd86760b3220ec36308390c3619c830c860f0ce4183430586720c12116c20b0459092e106824aa19302c4864442586c6109220fc363083d0e7e1af839e858b0cec16242c986760b22148c20f05210936106824c87430d7c1d0439d86be0e721ccc35f07310e6e1af839a87b30d841ec43db86c20f6a211c36308450d4e19b8352a393165486550c586c243128d9c35f236545e61069178a2330cec88c51c780a6434a38ac8070e291c8e39181d29c33386470f8f6508863d4a8e2c7530f5f1f443d74751900e1d428e1c5e923830db48dfc7770ff93d7e09191969c2f385c7af51bd84b202c412451bb8e1e1ff28dcc5270c8546de2b6857309ed46d60c89102a36701dc29483a0a363083c32d8655052103e607e80f900610db61aa836ca35f46bc21584450882394a8d7d1af087210d472a51af9cda113482b442186c6108270cd1af1e96113470c51af888a11047094e17a35e385c2268f48a35f10e421a8e12a35b07bc18891ab82f606a28d4c43920b11c7e226843920b5194e3b6871e83030604329840f0931469e32d8306a34b09041835187a30e3ba46fe84331dd90dfe026837e9b03386479e819f1b01468e2c9859109ed20164038804961b2c345824b139a0a31e40cf8c96961b2c342078b12a34346848d181a3034a319a8d1cc95033e31da8d0cc8918de0684681519f84ae091a8cece5d20ce10b482f519b9d0641ac21b909ca3331abc35a868ea32f0d54022814722ca0db2210c5db084128ee51d89d4a06f18541c884709ebf387c7af84371ea539467289037086e407a210c139084146561b0855b09ed28ee52683111475464e02790fea323386c6c1819f1e7d0c2619c8308a31f04bc211518d8a4e148c360427d841209f2545ca85081e2a2a8c5c363025e10828c4c65b0611461e8c38e03085e381a8c3c449086e3c1a804c6d3201146161b18420a30702148c0c7df0dfb1f3c37e517f9ba20fcc6eb504da09a0fcc82a425581ce0952185c339061545f619c865b061545ee0c381c0a2f3156c05c824aa2ef13fc29a51758b3e166c27b436986aa0da28b9c207013a08f28b8c6df099145be35a86ad0c9145b610380a704791dde3e78776a2d7)) (q (ReplayFast.packedGroup 6 0x4f86227861d091d49e630c9278a7bf0e641d0806d07654f7601f803918e14f4e093827f27a608529edc73b0e5d4f663f7827f0eda0c542f553d78d9a4f561a293b70c5d4f4e3a6872ca7a347643798762a79f0e9c04a522383de488a8f6c50d23d94b069608148a793049c9e453cd8a1a4f2e0238214a793172420b53c7a64e1f529e2c09704994f0e0b48084a783004413f53bf8a9e160a9dec7350eee4eee286804706d54ee62a18568a76f1dac40553b58d9a4ece317880b0ed60d229d8c6cd069128f618b8a3ca38347042f553af825e05429d6c74d04f94eae26f93a989da17f29d3c4d304f94e9618a8ac6a7471dbc9d0d0d104394bee02392faa73f006401380dca73b012404a939b803e03729ccc019004e036a892c36d224a15929cbc019004e03829cac2d505ae2a7a9c9d30d0ffd4d2e270934aa7230174042538f8c4a17a28f6c04723da085a98cc3e326314e3624983bca717042c99f537980be4de29c4c565270f4c343f6538586f6042c00580828fb3042c3ec53838a36017c2d6938181064604299537f8a36017c1f990ef070d1ec639287b1250d4df63148534a6f70ec486c537987e60e1a9bbc03904294dd6382837aa6e71e2c3ed53718a3614ca9b7c54323eb13ec28d85ad0a6647d42b2536d8e0243c41dd50e7a1ce0eea99bc05f0a364cda9b5c5cf23094da63399312a6cf06e40704ae595320b54572536589da09329b1c44f23091ca63c18728a6c30b5416b8a20a6bf139c2c1535d86720cec19e931b848e4c6c122535ba1be14c29acc5a50b014c2698487e0a6af1374273857ea6ab04b4148535382ae49dc9a8c80902e14d3e1d6848ea69b153c890534b89da160a7afc44d1ebd4d2602f8084a68f010c0b3929ca68b482c298534380be059c04253418eee1fca99fc09d01854cf686f8532a6771de499cc737042d4cde3e78083080614ca3d2c55b017209321adc7a506b54cd601c8216a55f4abc4085333a41614ca998c54309b54cbe2a483baa65b2684991d32315614cae8c280190701498e3a79262a6470b4416a8af0a377048c99191bb10354c8e27e9322a6531e8c3c0520d8a02483410b5327897a03bc0e9532591920b4c46653238b864baa990c72d21de1f3a3d2c7a50e691bbe3778734a63f0cec19e931d8a5201dc116531b89ce007c11653198a9e447a98bc51107014c561d2837ea627141c10a86f122014c4600f80daa61f011c28692faa61b1cdc10a530b8aca1fb4984c73704254c1e39687350e6243c438287e70776030c2018564a60b1434023821526071cd43bb836aa60348840d452ff813e4bf639a8705018d4bee8f68214a5f3146c1c252f78d664bd60ed84c6a5e71174978c06d073d4bbe053854907794bb604f80c6959f0c4418b8acea5d7188c22285e88ea70c5451747178ea61c5c0b852e98e661fbc2f252e787ca0e02972c5cf0bf94b8e09c85db052115ee2a7857a86fb01341be52e180a20e022b1c7e70ac54b7e10892dda59e030a96dc3e506f92c5e8e587310fce141c2b24aa3962e0b5455152d986720cf496552d7949a0b4451552d586720cf490052d3813a031a968c2ed22e7150c8b952cf8e061cc2966d1c525114b2e0568244a59306840a452c78a36017c1c452c58a260dfa961c043028e4b063868214a57f4adc11a52bd8a3645da19bc33d066e09da95dc45d23154ae62e4812706b54ade28992b587520dfa959c215256317a4957c7ef0e654ab62e185e8a557173c8c7528788f64a1a954c3310ca21caa2ecc74f0ec517562ec85d4a54f010c10852a58dbe4692951c0d5254307dc0e0529f8072142c94ec08525371bb410a529980ba00ec042914506d14a5e1c183aca52b064c33284a4a5271b6c322529181e203cc018528f8daa131a179c17b0ca20bca946c20122b513160fd84c4a51707fc26452898c0e056415e528782ae180422b52858ea21d6a941c2790bbe0ab2940c66d207d49fe867803105060b2288dc0ad041a446a93ec2d502aa180c15e527ba4f6404431390b6a4f7188c3149014a4f3058c23952778c0218ba93ac15502ae289a939c1370266079a938c339030e079a914c0ff0b2a48a2937c187061549b60108023004a007c0fb80d5011e03cc08d526b8442099a918c2490b3248c2934c5a102020ffa927c159249d499e0569264a47b48f41b552658aa209222c4c1f50b121b3c3a392638ec60d22930d24d0326477c185525f8092036292ec05d043d496e2ac824aa48b49140d452598096025292bc15b058949560b18470a4a70d8c1b084a2a4a3061c0df524f8c0e0aea926c3c90322129a925c3c1248d49260ac860721c5491e35686b1094e077c1fe52458e3a1d72390c7150e41490e3298678a483013c06c523f83be129a91ec5352477437c3b851e9a3d20d22907c339241d48e602590f7006148de0268698a46b1c54919c767069148c62ad83fc83571c6c0d5522f8aee16e2916c1890381477e12482450ab6477a915c2750b0148a61c783fea44f1adc2dc522583f6480a911c3470356488638e8768a3db47b41b6521f80f60eb20c2c183030a023a895c0d1225548760c181850061486e0aa8174a433173c8c552178d5e1ad434a52158e0e1fb2909c6d50cb61a52908c6110d81483e32f83090bab1754360520d8a6a482e86f872ea413198c18552078cb2) (q (ReplayFast.packedGroup 6 0x2952142c2df04420a12ab4c04f02a10a1614282c6aacf1ac435d82e90be2190a9b0ca3f05a2288a235c36306be11aa2e3c5c70bd54b5e9b092d6aacb083c1b185db09ed558e0a08a6eaac30a14164555f82c211c2aaec0150459556e0c48422aab3040c0f3555781620922329d185095106a633c8653035155560ab91eaa9ab0ba4a6a5553a6a218baaa8c48722e1553e1409118aa9b058c166554b84024a3aaa4c15908ad550635886bb2a81517602f92c728ba020a3c1c7832821551e0ea84a4aa8b103c22b554385ae0b445615541891a1902a9fc4d902e954f6140941caa770a04a0e81dd059954e60aa82ba8dcf020c32586e6aa6f129c250818d230954d63008458aa6705540b85531a3660eb215ec751057954be28d920ca99f017ca679370aa5b0aac143832caa5743d40b255298602079aa93d4611f29549630182d50c61289e3018a26a85700e4a1547218e4205c2a91c13503cd548607b80ab015e524ca7583faaa3f19cc337900eaa3b00e499a805f0df1546e0ba88090c5d4f6e9ed8214aa33058c1655517891219229d0d3a10e5954560108094aa27158c39854118a3e5042a88c1d708e1543e0eb84c8aa1b1efc3b2550b807e448c99f5509807e448c06241c785ee0aaa0bbc279249d05ce0bb81c702e5541e0e581a8aa0b048c40d5503931e2b6416b8b24aa030bdc19654ff8316023aa7ec6cd23d553ee19180e0a3d707cc8f554e38156538aa7cc04d012953de0c9830ca9eb4edc1a254f380ba4512a78c51d27de53be8748532a9b71b340f994daa9db4edc31854eb80ea11941cf54e98dee020aa73ce59292e3a1aa72c60302aa438a076c01501d9538e0d880d88f071cf43c18f9ca9c311ec8ed54df815606c407054bf802e52faa6eca5d05ae28faa6dd27d0bb20d12a6cca7f05ae2912a6bc2d312a5535635886bb0bf2190aa69c0371949534617e824aa99f460404154cd8c4a42baa65c02701b1032611082ca818b032400180c4a28b00ec04191450fe553260c38308a87f50fc31854c785da3eeaa62c2630b45530e05680dca98329b45198313148152fe00f8094a97b01b41ce54bb8b86048c13f54b9a8320daaa5bc1490022031aa5ac12328fd52ce05a8248810300e404046eb84121baa91ec4ff24794c2e283930aa7a717249e9535388f64d4a9c7c4fd271d52c601f93f8a59b05649665453813a514a9f9c03527e549863329260a937045492f546d8a1e51b2a0bc51d282d4f76020836ca25313ec894513789f644da993c335264d057e0af949aa45b011c9ee42f3862a0bca8ecc1ef23b1456e0fd922c901f198c40741fd83fa456a3e0c2030f8152be27f87f2a2cf01441f09166a5f7143422492faa95b150c11d54ab8a120db2a54c3c501f60feaa53c04b0a260e9486c53cb89fe4f2a92ac61924a90aee30182baa94b07ec26154a380ea0e6aa50c1dd03ae06f2a4fc55307b9527603881e6a937089c165549983ee03cc0f35497888e113473f549582464b0294dc51d0439020694d8080a92703dc0f3549183e605c2a47c20b06be14a4071548d83de07d40f988c4a9171f1c3d05489881e12b473754878b3213da925c3c12496131c0ea81d9094e1adc1fe54858ba217f2a41c0ad0495520635886b70d1d51fe2e1827ca8fb144c970547b884e2e3aa3cc1a1013e0302960c043258151de0dc9192a8eb143c2a8946ca81f124ca07938ca8e71e0c39a5343806e4d0aa38c10b01814b369668454a8df4ccc10a546d8d1a15f2a35c1b9248151a60218214a8cf10e42f4537b809e144c9bd5465808a0db43b7874d024609f493e9196a8c7192c3855461815a0922a2fc5510829517637f8784a8b700e402e929ca5b7144402892daa853014486c45318bd250a429854598fae14baa2bc3a321b14cc610384fb26615156013801702a1514e0d280c6a8a317042f4544f80ba207aa26c277045e099aa25c3f328794d6e9ad8770a8930fcc3f190f127d9449e27d9126a88f147429953c98aa2092a870c3f307711fe687087f88dd70d649e481270dd551162a8857ca887140489d53c989264f22a20c2ed22d950fe40287d2a87b019428f8386a5cf014428892e68dd71e8c375406180c21b8aa1dd11d0ee94d7e26e935ea39b14448e6543986960cb2a1bc0b90ab60f72076c01f01b103ae07580ed0dc547e68fc8676a86b0b241658285286708a427b47b58f6a1dc2a18c7030df550be3678342a85b47e433c542ba5360222a14c7ef0fb9509e097841ea7b3170c091836d0ede1de43ba874d0e224f62a12c54f07a9508e036839aa84319940c9830aa83f0c5c18a897ca3f71b2432791faa24b141489245c78b8e194413f51d380ee474aa0ec3252311506e36c8648a83348ec299541789fe4df2a0ad273230947460ea91d0a8271b6c8d252eb89fa4baaa08c06504394e3604f938ca81f135420b540d842a4c1e04f8541260d448e38291228ef719b43bd540b8d7616e2a04c62308fd501e32c84a0a80b15442c154038aa215faa00c25724c94ffe2a783d8a7fb1b7c2dc53fb8ab60f6a9fcc4fb22524fde9058214a7eb0ddc1ba8a50a7e7042c06453f1813e030a3ecc7d900160dea9f7c51d00ba08721adc5c1024e0d6c99a53ed813e4fa29f5c51b00be0e1a9f4c54107754de628d9378a7cf147492e53e58a3614d29f1c73b0dcd) (ReplayFast.packedGroup 6 0x1c543d6880529224a1c21c862eaa6b055c23d9534acf7121c1c583b0acbf09dc08085a12cbd45368a695e6acf31b4434744978b1a0cd425c87670ed21d8c3d693270e56125c22b567783ee06f2b3ac02d230902263068470810f02240008086ace70c8c93756718db61234260566f829e035c0e1566d8a9e0f72b35c5250d8159a6b3383dd09be153c86c83eeaccf0fb41f496658a224362b31c42f088e4282b30c20b04cd597e39f917904cd5976038839aacb74a3413b565983ea0d1ab2bc4ab081e4272386c043042a1c340a15655a0d2594e219905aa753143c9d4857caca30d841ae84ef09c615f41f3564f8bc2293ab16d62d20dd563e275958eac9b099c13b564b81f209da42ec85b10ba00c2b24c5d10521591e26e84e70af9591625585e1233553b6a768348ac87014c34c56418a9a15f2b1fc2e522b9052e36d84c8828b052c00281448ddf080c02e86ef04212b164f48ac5062a2bfa50cc3131431148e2aa8522ac2b1434b0a533b8abe4cea578c65b15e157460f895d0ac7b196425355618c265582142c613050954e616a9538ab071b6cac1487b8cbe21eab1dc65923a9546630c9518ac730a9c34682aaa5bf00fc96f4a33948228cc4e4525587164952b1bc81d235e110c2148e74ac6b45e41f456338a220dfab18c52107ea52f2b17c4391b7d58b685084371d0d583eb16960f1c1958b621a844d1c05531614091a68a47148ca6255078282541ab15c151055503d607a811a8fa31f44657532f814e4cbab14c42d087e4272b13c445087a10ac7375625ab7a292a8dad1b527fd588e223842f1a651f4665a8ca518d231fc3e88c9eac431444abb40c1813a0684060561f9e0e381c21c8f1aac3b142478f4e359c5e38fc21a8e34ac37049421b9196ac330abcaf282a8ac2f140485b56158a0a13fc78e56138a02141c286906ca003584c22684372001584e7ef84391fa95846b088c8b192210d464d5611ac22113421b8d32ac23345c21c8d0cac1f10dc786560d8b8617aab05c5c10bd558267748dfd08723bcab03c501289d020602e8080ac0b17ec2f991a2abdb0c44af6497185a625c2131c2632b614a662219298ac07141c40f56019c0a059c76546eb814e1baaaffce5502ce3f5aae5c20f2b9557f602f805d1eb14026022844d201156a62ed95a8a5bf027496f55fb8086322aafcc507042957de825943d1ea157d61f98f00a67714148a3501d9a0e410c771901d00764ceca5755f38bf61452af7d5ef147d57c696b8956abdf271c1888a30abdb05ec9114a9d85aa2a72a6bd2d729ae259a578c3250615279e0498a50929f2bc457589e713062bbc54d86cb028207ac16a9588913322644a74a33862228caaecc5072a1556fe939841eab7b57644e9489985ae2262a6ec1ff02352d06ade95bf167611e45a0483da9ba2562418c831107957ae73784351cad57a6280950aabcf1b3c1a4483385a60b5c4b7483190620b5c41942b98c060ae254bc17d02f62a5aaf2c12d02a1578e1058234abc307fc8a455df82d238b2aeec5f70c85576e28e920cabb30c4451c55d7819a034c867543585be55eca1a543385be55ec0b195192ac250caac2d1a72b0a462256bc1d703c6046a50dc6b12349276e4ac814114a9253e4ed82d1129d220614882ac907b220441e49e394360c4c18b89e29437286c1888ad691bb237448d519d80ca087a485c4b12339237646e88df062a242aaead03709ed574e87b890691bb0c4c18b88dca4ef4edc93b55d183e607ac46f55cbab9600c2ad4c1390845544614095a906114c96a8884c8920f012404a4903920e4c9416b82d51205241e48c88d505a2241aae7c1d5098d245e36686cb122d57363008904a6230054988494583ae0b2a44cc94905a62512418c83305a620c2440c89905a22202ae5c6bf2a4704c4a9154ff831e53faae4c6cf0689571e02380431ca957163668344959b0c4456642b782aa0adaae1c5210741550e07b83fa931703cc03c497992f20b4c4c54aa3aa862a8a37cc0390df2084255fc6010c062afaae0c15f24fd56fe23e847b166956f64c9899508ee2662564c521073127b658c89ed062a2b22addc157264d2a9e0ab8155154d557e235955e96971b343678b4a95a705f40bd8ad2ab7302ac05481e6ab6f014406c55b5802a005c08155b380e20e72ad8c555049156be05a81e6ab5b463411655ab835a0382ad4c1dd0591569e00a801f01c1569602795a381c256860138150ab2b0b54aca559f8c4a42a2acec2d708fa562aacdc5772901230e1b19295118556662aa8246ab2f1ebc3b446f58dea4fba9a8d3510c61565636281eb08fa0504ac9c5e12b1153261d483e690f70c8c14494c8906720cc16a887aa7bf4f7c1d5559190ba216c27b558f80460e722eec4190bb920060f7831710024edcab7550783d6541c1a2558d83ae131aac5c14103e60c5c25888012a0f1d9c3b487150e3a541aac4c1550c06554aac3c1d708dd52ce18394b3061156160c78248ab03560416641a9896206a2ac1c48d251556060ee830caaff0504aa9557d8a9615f2abdc20b041e0b1aabcc55528c1541ea838170a48b12c4179831502f64912abbc54b0afd55d601c86f92669521e2ce9486aae70a24184557193a60c5c547556f8d8a1784317556da1ea0542949c2e90be24a4a404c809292155ae52e895908fa)))) (q (q (ReplayFast.packedGroup 6 0x1df46248c22ad633094b4b8bf909be13e4b588be72d6e1e1c60856b7a906467c6314787808612f425c80a70f0e0ee2b58cc2509c2137c25e84b9025e4aec2118c23233e3124a41877f18221e2cb57c0a707715a5e2708c2b0fea30c426f84bd0972112c5f3918f2576308c624877f0f2a1e2c20395d5184a467c2d983b917a2029ca418c10abab138495d8c2317f231243c287372baa0f8cb3455d5820a5754b34d44317a15756057804f01b9551e25e84b90066000c01f83b917a23094610c3e317ef02bc06e47f5897a16b46058405184e1e443cb90ef0f9231245e38c23089610f45f392bb1851069e1cb84e109f2069c5fb87f5008a30842238b7506ce1dbcaa3879d181d308627084f918ba2fb45d68b750f221e4c62990ef0ee231241b38c39086a4aec62547f597ee138427c8c210fea0dacaa3c76f0ee243bc3c98c49175a31746278c3b088e315c22e841d228712f425d95a107ce31961e08b70975b12f45d647f58976110431187f506d92fde27c84bd0972522c3b790ef21e231248a183b50772025c0539305097a13e4a45876f21de31245ba84df097212ec6008bfb18ca2fdc22e824b0492467c39f8b7aa9174eec1b384471805450e8a1930517f5450e27c8b752916551cb34914318ca011c6108bd707c65752632d69718ca2ffaaeac4b9008e4eecb578c210eea041462587c9088e5752b34c4b91802314c5ec93bb2d5e111c1f18775020a1f24aeac4b5032a037a8a1c4f909c212f48a1845d0fe61de43b887370f26101c08295d507c64e7c8c255d5a66a2f2aad0c4bb16b1551e9828bfca91713e45ba84bd097602f40208c2106d61de43b887370f26101c085947b2916450c22e8c4307d2111c5ac548ba8862ffaa3dd4431801450e22e84e109ba12ec20e918500420e841cf83c1074e2d642238bc098cb303c3d1877506cd30f63bf90ef0f161dbc1dc800306d52dd625d84410c460d9c3fac7b508fd1dce243914a8d53012c9d745b3897a12e45ba41a7872e30f427c86a9097a12e40e781c90d422f0c62d84470fe61dcc3bc87750ee2042c39b87c90f262f1c25984b5080a30142d986710fea1c743e081a6987b30f41cb4c63897a12e425d8b3716e62e3c62cc38b090e0eaa5e3c4b9178d30f660293bb0ef21cdc3e08bef09f2011c6108c4d00964eec3ba87c90972316c22384b5032a4eba610c435184130ce95d8c0098430db48a18c0f897212ec2e084128ee712f4203877306cd302e25c84bb0b8210c4605948b0825302e25c866d086212ca5fac0af00612f8e0109184978f19b42594afb82165aa21cbcc6315f62f1c6078c212d6230cc1cb8bf509762f8c1d483a518b230f40b586291892120c3dc878097c75ac46198afb178e01341cb8bf5097a599463285ad09f610143cd873728d2302a57dcc63181e30841cb8bf502ce5ac46198afb0f361bfc39b808702162f8c9738c65181613eca3452a5815202bc1fe4c0f981e4a9297cc4bd097215041db52a598c608cc5e38afbad6230cc25e8405080e16b40858afa981f4a941178c0ea54b318c3c890ef189230f43cc87df0f361bfc1cb8bf504662f1c01b96b11866017428e8083010a449c085816918ca2f8c62c83a325b5317e0418c518dfe1e6a624c4bd09764be25c5c45d16692dd604f83b8872f318cb588c33072e31245ba8791097a2e2c6328bad8b5a10125c5d6b118660e5c6248b750f2212f425c84bb0a224b9c5f18407013e042c1dc8bc70f124c543be92f918792e261f280de96eb12f425c90f1076e0ee42a0809f15f731949738be2872f5ac46198053097a12e462f96b718ca0e5cb21838109c2318c2d684050f2243bc57d8c59175a2d6c8c7842718a12bee25d83a907462f1c9638c3c935704bc0184397ad6e0e5c1e089aa94170d741b895d49357319462f96b11866014c63185ad175a11d4946813d0d4e12f40e481d10d42282c91291d715f626ac36d8b8905ae554a505d3af02a204ac25291030d5a1adc2dc8a0b16ea12c45c54bad8982529426186ad275e551a1cbcc5f2d6230cc02984b909760e5c62c84c1294a130c35793af03ae3144237947a872f5ac461983e12d6e319402984bd097212ec63185ad072e2dec5c18487244a5684b344397ad6e3194b588c3318c616b41f084b909760f141cb96b917390e5eb5b8c652d6230cc63185ad17c6014c1ae8bad090e436495284e5178e5afc1fb83970062025408c90f4ad7f12e4b4f8b44ad7b1b7c26052a58972042c5a292a512415aee5918b1d2d731b7c7fc56b7ad6230ccb5ac0530a220f7c1c056b38f2a1f6ab58d30518155abe25e93bb0ee6101a13ec5c904f95ab63148538ad5715041de56a9806a020a882c595220a4992b53d5990f4a0ff2b52c33b0c1e1b029fdc0b927f55a6e03b969aad47183432156a18d620ffab4fc6df0b2a131c0ec83fead3b42f4116569b8a520e7292dc2ff24b54ace28592b2ad33175c2e986c09dd310c47745697888e5a5621a8f06ad27111c2268e06ad23102c3b9c7950ee55a3e2e685cb0d8149de0fa86cd24ee0d2233ac64f095619d2b46c14d029e03e2b45c3090276199432f841c89b3050423c817109b2115ab44c60b0c1213dab43c55129055a1636c91b70c1217bc32156838c0211ec31856818c1a208e1c588232cff078c1ff567d82ae180436683490ece) (ReplayFast.packedGroup 6 0x69c25e84b9097630245f0805107c2436462383a3187631243bf878b076e4be429d8c17082a3034a30824f0f0530260d38bcb18ae4ad45e28397097a042c203879121de312461d83a321b23174029844b17e12f2e2098397179631642098bcb034e0e5c25e84b9188a1ecc3db90ef21e21e543e38c49080e30ec0828c0917c201441f08c4718ba4be425a8c1728bb065487f4c0982164c545e24bcb87ca0f7c0d38397097a2f2c21e8bdb188616cc3c4877d0f2631242038c3902164c545e04bcb834e0e5c25e8c450f661edc87790f10f2a1f1c6248407080a16945d985b3021630d498a8bb8976712f425c8bdb17aa12cc1db86670a7615f223fc6db0981104e209847f034e01341c0447f882611fc8e6841308fe2ecc5e58c0923ba0e5c25d945d28122d62a2ec4bd07162d3ca04cbed088a314a604c397097a12ec8ee8beb16b259ec5a74beb887a112c5f54bff8a9e13da5e5cbb3034e0ec41bc4bb3834e477497392b507462ecc5d78bd328122f2a5d9d1dd0746069c95a84bd17fe2ecc5fd810b1892101c3ca877e97ff069c95a84bd17fe3124604933502161cd43cc840698130de41d18bb68f7b042c203447f8826069c1cb8c5d08fe315cb5f844b0702014c5f8447f872e12ec62e843d0c4611fc20981a70f7a1cdc1c08033042e30229fec5b50d814bce1d392f2a5f312f425c96ae98171b549454ba9a3ee09d406f4b2f89fa11140218c45261a1ef23e2c06d17524bcc22e84e9284610748c2818d003204cc04a81ff29251ba627e913a896f1b54260435b8086085a0d3c1a709f20e5c3e284b706b62cbc2d692f927fa302c02884bd1806310c05786e926691e6e2d684bd080a1e6ca2cc73726694be625e92f9080a1e4c3c453fd8b5a12f43369377880a1e4c3cc87e50fbe1ce2605c5ad097a0f8420287910f3643c439b92f917fb4cd45fe4b2f834e0e5c3e28c0b165e11d4b5e4c058db216e25a9c60d0c812cbe3e2839708ea069c1ad85ad096e2d4c25e84b906e20f845978b45248e13025a9c7c5072e188c23a81a706b616b428884bd097630145b18b5316d65504b404c4d89a614ba605c511096e0d6c2d68c0b177a313425e8405180a1e441d290ef26b3312461b4c4d897a0f842028c410f2243c497c4c0b86b616b425b84dd097a31341b883e1080a1e4487790f118924be45dc8c3518864bc4605845d187d31360288c4d18c30ea434c4c4d8b5a01446268c49176e0e8c34c4c4d897a30663bf879508092eae3cc87df0a710d6e2888c09096e13e460c8c5717560d6a60cc62318c21ef43dc87370fba4ddc5e282310a6a1474606435b8a22302425e84b918320d6c5f891f318ba112c59b924b165130662888c0906e24d64626435b80a231749fe8bc509764ebc0a88c4f025a10c41ad8c18a7fb04544838c33804205425d5c51118122eac25b84e109f206549fe8c5718ba30cca348bf1035a06cc99a8bc5022a0ea4ae95409a8e64cd29fec19518c21edc3e38c5d0f9b12e43e64c61988a316621e8c5c989b12ec1d483a3178a30ec01c945c988b12eca044c3389721cb439a90ef0f96312425a8c3b089610f42188bf118ae4aec6274bff8f0a1cdca2147cd887a12d225bc51109c212f425c87cd18122f2c2d684050f221e5c87787c918922fec6018c0b0cda12dc5e38bff034210f46198be4980b12f4b5d47cd8a2213e426e87cd27ea2f842d684bd0972301434c84050f221e6c87790f10e6e312497c933517a62f545d794bd2c620f049fe8b44980b30145d780392bf21cb439790ef21be312429c8bd30c460e8c5ec4c05874a0ea45e98bd917bb146c624862321de51623e6c51109f21f3425e94430e6a1cbc3cc90df080e042c5e282330462307c60686250b092f0e1fb95b28f9b12f42d68405188a1e6a3e2c1a7072e1f145ee87cd18b614446028c611786014c1ba8bef08962c7a5e1c66d097a12e434c91cb0e6a1e643e584070966042c21e8bc30752315260ec3a50d311f366028bdd0a22318425c837106ee30740ca8c5b0cda12dc3e68c458e6e472a60ecbdd18c212f425c8c5b07da302c6268c1d13ea0f044fc4c1d83424ebc5f747c5834e144463084f9072e1f141f08c5b188a19b497c90f10fc644023e2c1a700a214446308397097231640ca8c5b0cda1f1425b8097015e1f0c62290f12d551f1625e84b90cda12dc3e28793183a101a62cc1a700a2144463084bd0972038404b80af188a15041df87890f264d642034a61874e4962209c4bd097629945288c5914c1069e0d3841318594d6608280de8827069c2098396a5631894906821709a64ac23fac4310896309c95d8be6882730ac27084f9097a12e425d87f518622fe42098c290c4610f423f87b30f7a1edc3dc90f10e6e1e543e387dd080a12cc2d286670b0259a425e84b907c630941db84d10a69104e2708c2b0fea30c45fc84f9097a12e425d9359184e170421884130f4e1e7c3d087370f261e2c20381052a8e08529acc4e118561fd461896972d6257549ac5473a8e63122aeac4e1097a12ecaea8c4918461174632841cabab13843fa8c312d822f4425e84b90f021dfc3e48795096a101c0d095d517cd4d6625e84b92b4211746118c490f021dfc3e48795096610143339358ad830f8cb5fd5a1090e2c7ab58d697184a5ac45e883e90b6656843c4845d2d6f)) (q (ReplayFast.packedGroup 6 0x1ef459a87bd0f8b01c40d38797072d1ef6946863108ea01c41cb84bb091a2bb4ad08b65133e0b5c3d1844b18b51e9e25d84bd091a2caa318c071034e0e5c25e84bb0c620f043d387bd16fe12343cb8b708f7b01c462d8631078212ec3d384bd251a2bdc23a839716e212ec25e844b134e1ece16b87a28f4f18c41e08071034e0e5c25e84870f2e2ca23d1c6a70392074435093508f430b5ca7646318c62121c3cfc071034e0e5c25c8797166d1e6e07b83fe8f2f316c223844b185a2fbc3c8c05321b11e36b4c841c8c6312ec25c928d161611d403883970f1a2e7c5c784b909761a9c0e886a10bc22e848fb89b7142e050416b88090c611e3625c84bb091a2cfa3c3cb7116fe17845c04781897212ec59f46f5803600b40a846e98216207a259cb850bc22e1a209c06d120d01c620984b30dea01c40d393150dd22f02259c6f509660e8c03885ad072e069c25e87810f3610143cb87c9178e112c86c805317c91e0637a84b30746069c1cb878108964c5486c805317611e061cb84fd00e216b43368bc70f921f2c3f487fd0ac213542f54413872e01c4209878118551e0e36a85b88f030e5c038866d0b5a13f425e93768deb0e5c03884130b5a12f437a878318451bd603885ad0966069c25e92b5080a1e448778c49176e1e6c5fd44b3872e01c42d684b30f021bd23c1cc1918911e062d684bd080a1e443cb90ef0f9231245e3843d186d1bd627e8c5317ba30e2259c39700e216b427e84bd0966188c5d584048dd31e6c60145b38f261012259c39700e2104c61481a7262a2ef43cd8c00882713f45d687930ee2522a038c3970b6601c46188413088e3172209c4fd18622dd462b83670ede43bc3ce8c49181e30ec627845d22860ede25c84bb171d01c620980710b661e7c2598c2b07c630941cb84bd09721ba437a853b09da0edc3fa96b70f111bd62d984130f3e01c4259839718561ba42188c2708962f9c09783e3184a069c25e8c0918224be43c4877d0f2631242038405184604142d287f508ba15f42eb841f2c76493492046e9882616cc038879f09660f8c0d383970dd230ac61284bd0972302460892f90f1a1e243e487930f051ba61f18c2509fa12f425c853b09da15441db8c110f1a1e243d1877d181e31246138c2325762f9c3c38bf889670f8c1cb84fd097a12e437483670ede1de43ba877121de1e7439b87c90f26312460784050b4a1bd46218c35187e12cc333964725e62ff45dc46f5897a0e5c27e86e906ce1dc43c984050b4a1dd43e4876f21e2069c25c83b725f214ec604857d182a199c25946e989fa111c226843518862fb462586e9189230e495d84e909da4bcc6048bc1182a1fcc88a92f88dd312f425c8c3c80e316cc20983e90f3e16cc209839709fa069c25e84b90a9e01c437483670ede1dd43b890ef0f921e4c62484050b4a1e0437a8c388f030e5c27e83670ede1e7460787710f261e043d087b318951e0625e839709fa0d9c3b88793080a16943ba87c90a9e069c25c86f58dea12ca374c397082616cc3cf80710a9e069c25e84bb17a230ac3c08c230dd22ed43de87910f3a303c613845d18ca318a3c0c4bd097231243c0877f0f921e543c146e98f66309c60787a70e6e1ba45fc47b3874e12e425d845d28460f045c740718f6630ac2188c2708962f9c0978bd1097a12ec3e284070f2243bc6248c2308ba4aec20f84e907824bcc49781ff023601c41d047c589fa042c5da8bf9007e1f146118c490f8f4c343c247c5874e1f123d9c4fd097a111c2268bdb17da01041b5876f0ee243bc3c98c490f42101c61c804b00da04149e7479f8b66104c1cb87b307d21e7c3e387cd9852111c62947c789fa2dd43dbc43d18551ece27e83e30f6e2dd4615843d0f66013c5fc8b2f17cd1ede27e84bd097230a46208c53088e318c1b3919f0ede43c41dc92f9012e4f2460947b389fa12f45ba8c45184a30ac3d987b721e21e543e392f9080e1f34608810528b91e7e2d9839709fa1e7c6148bd906ce1de439b947a8f3f153c2d9839709fa069c25e84b916ea311461587b70f2a1f1c3c1c4050966169437ac6670af916ce20981a717961e0c1f283df0dea2f6462085b30f121df43c987bd177a4c549ac46f5834e0e5c3cf86f50f2243bc8788baf0b662f6c2258b8a975f4ad425d8c431772112c9638be9186a014ca2b46f5834e1e7c95a83970f42112c37a87890efa2e2c3de8bb100a643641d18c49176d2e2e95a84bb175e2f24963805328ae2f4a37ad2b5097a12e45dd8bd5175e2f241dc92f900a6025c5e790d907462f4c624926528021e1412786f517991e865ed87bd17811e7e0d38397256a2e2c607879f0f421e4c3c587c717662eee3de85b317712ece25e8bb2971712f425d8bbb17ae2e2c5e98c490f021dfc3e487950f162ece20285a517652eee95a84bb177616cc61f8bb90f7a1e4487792c7171630d25ddd2b50f1a1e243e487930f7a2eec5e092b5097212d40ca81a11762014c9d747bd897a1ef23c1cc0d17c21e0c5e58c57034e0e5c25e84bb256a2f1408584070f2243bc3ce92c7181e30ec6278b8b87462e2a606cbcb18ae069c25d8051181a1e243be92b521b22f141d192c71875303620983e11796315c62392f9182e12f425c83b70a76302625e84b90976520ca30919f0e7e2dee5bd848716591e0e5e58c570826) (q (ReplayFast.packedGroup 6 0x69c5ce86e1161618b403887810a26143c60f880984660eca0d3c2010dbe12e40d38b45090e208a0d3c2010dc20f0403885df0d4e12e435081a708ea121c317880b0ed62b840e486a10691069e10086e107820e5c03884b910462b843c085130a1e18b40d38b368c5b01c42ef86a703921a842d6862c8f03080436a83c10c3a0e5c2fe8070878308041e084b909761b6c5cf43c1840212e436d83c110462d1a254c1ff09850f0610086db0972121c5a3439784021ac435780710bbe12e42e885cf072e1b6c36a86e1078211d43e2878107162d1c1e080710bbe08042e883970db61b5437084750f8a12e425482cf2232202416b82d312ed20264c482d5154112a610086d50db601c41e085df0ba20e5c37084750f8a1abc35885cf0f020e2c25c84a915c11f1635384b903921a8425d8ba116162e7c40488b127a90f0610086e10db60e5c1e087c4901312e425d830f062e0c4c50b90bf15a11f1625d84b9173e2c2c4db88b1097612e43e2847d171d1f1603884a98bbe1a9c0e486a127650f0610080710b9e1abc23781d709850e5e10086ad0d6201c42e784a90782433425281d503be0ffc35786db0dbe1b5437084c30f8a0e2c4f984e10f8a13cc276943308ea01c42ef81c90d42253c1cb8b6113462dbc559814105ae56221cbc0710bbe1a8c0e781c90d420c5c404889316be0e5c4d0489388ea1a9c40096be90132abc558959d12dd1f1625d8b5916ca2c8450144a987f212a41fe47818f8a0ffa1e6d2a70086048c8b44201879a1e0426481d703b245ac10084b9166e492c58f4781890e080425c8b3724965afa1e6c201097212ec5c788090403080455e91f7155208043c08abd165e01c42ef83cd0d6e131c94681d51126494c25285cf230a00b4a4385131129224e35384b90392074435084bb116255fc4db43cd912608043c08abd0c3a01c426084c7251a07540ec81db07fa0ffcb47848f06c20e341d18895116219641e684a52cea13da458c4b909762c2c16b89b6912b2254038489391262af40388513112b143caf94893a51a2af41008071097212ec5ba8b0b112a224c3d088b1079a131c2e584f703b214941ff4b758d4e1e0435080710bbe2cbc317880b0ed607241a44b2f88ea1302400c2d310012af68eb820115522af49258781040212ec5b384bb164201c42ef86a70d46073c0e481d10d4212ec8a58475133e05041cb9553061e0b3c8ae4abd80e21e0410085df0d4612e40e781c90d4212ec5d08b2f161626dcaca8397157a0c3c59ac2dd22b92cbeace89b696432bb45b3959d133d2aa625c84bb142e492c501492f8b9a173c866481983261994184478790321dac1a3478184021e0426084b9097612345978b9e8f0308043c38780916319643e6d2f50d811e1e92587868f6f0c5c1cb478184021e023d9c1d9098d18b61a493b70c591e7e28990b8876f139427a85fc872f12c4921890a84030e5c038820124961304243848923ae11d42ef86a703920744350928d2a0627ccabf898e872f1304100924b090e122459243538a260de2100c4c1090e01c42608475097212245a38997076e0b3c1cb82d715c2080414d8352876f12e45a380710bbe1a9c0e481d10d420eda1e9c59d072a0ffa1dbd5530282475c4fc4397859e0b5488c8aa8834f30c462b844308522fc48c78c4e81130d842878bfe80e30edc260892f01120edc03881a7072e12f435786ad08d61edc3cf94a5098607540eb84a7094a40dc2388419072622c43d983d30dea1f32458c8b109ee0f1c5a7479f876e1edc0388397097a2c843cf8b2896430edc3db8071034e0e5c25e90d900a61f3459447b7876e24bc3db88238d621abc41147b7834e0224925839700e20edc49786b1163e1edc1fc838b06f21e7a497c089097a12ec4978b210db62dfc597d24b16c92c861db84c0925f0edc2608397125e178404484bd09761b545c0924b16cd1ede3db87b2925f12f425d8b710112202692595a08ffb1ac426047cd98aa11145f747b787821edc1c0418d831a00c21e9c41b083213dc1e980310f6f014c5f594088f671f3422087b68f3f1ff462a44a983be0fdc254471b8d760ffa33dc14b0c1a561a1a2c67b068912ce910834481130edc25c84bb011212cc25b8ba089670edc25d84b901120e5c25986db173e17845c744b3a29612ec25c8b0b098a285c18b84b30e361d948ec44b3897212ec4db81cf0392242c5c74089876e1e7c038839701120e2c3d9847f09651ece1db84b68113452c25e84b91012075c0ec81fb08e2022435d83ff16e62be45c289a91412050423e87b29013052c26486af0d621b54238967f096712f425c84b316e51ff62208c2c8feb0fe41fd86bb0f8b078c23947bd87f20fec35b923e8cc3064c8f243b7897619841db848d166a0edc24687c48f471b6c263478789762c82318c7372bf10ede330847500e20e5c25c84bb0c622e7c1db89b70bc22e848fb86d5142e05043d182cf05ae2c2c100832906a518c63308631072e12ec3d0878724961ef23c3c4bd09761e1a3d0c6d50f411ef65b28b670bc22d62259c4bd097212ca3d0d5cf2c79198624387c50f41197632e866109ed1e860388475090e122494687a08f2f16541fe46318c621ef424387968f432cec35381c90d42264c3d08adc8f2f069c03883970f2e2c7a3e4c50b086219c4b0547bd8976) (ReplayFast.packedGroup 6 0xd7c1b0810108012f6e1ae83631fb23fec21a900e97b307740eb81be97af426421b8e7e97ab4254830843521512f4e0c4925297a316541fc4bcfa44a59425e6d41d0cb60a743494bcb86be0d8c0aa815710fd22e6140889290ff21fc93c88b8979309b41244bc79c8a392c2498e468307060c0a681be978b175c20e4bc18bc211f4ac441c7838e0aba5dec2e12a9d1276360849d155d2eee71d8fdb086e3ff25dcc5f90c8d2ede342935e976b02dc1ee4bb38a4a18349784bb183fe052a5d7c54b0a9a1b0256ad5b92ab1286615f952893e727cc70249ed8bf214524f0c9ed1432278418b8ad494330c4450c4bad827244225d5c6db09892e862e78422973f1aec358864887a303ec1e84b9dac26585477884fb1ddd17d62f785f509ed2e2e39784d126792e1e78886251e292e16a6690aa9707397421e8e5696ff15641844b7d86ce1474a0c4b7b8a4a18341d04b7580820daa5b8c00b04752dbe1d084e707b92d9e72c844520dd2d961f1934c96b352141534b5781ee03c41ec4b478b8609fa59fc041166713fc28e94b896633b3c3118ed2965f0bb49e0823c87a30f441fe4b2b88f6055ca9f9534964f1654ae14b218d324fd41bc4b0b8db612249454af78c325532576c66306192ba628e937c95b305b49a44ad18a5208bc88c822c957b4fac87993ee956702e42ad8248955f5a6421145698ad243548b64aa9848a03ecb534aa185a2486a50bc44727b9283696890eb0e5a472a504c5d50521281e17c82908d7f07fc057915f0d621afc2ce95212515280e0fb81be93ff2a8c4dd49ab809626aa392c33302aa1c924f9c9f3089610fc78a49f39e36111478749e983ba0c224dbc6c902fa12bc91149a9891a452a4d3c65f2ae5268e12280b1816256ba4d0c5f70c8d267e3078648933b38f421b8fdc9133141c44c4997a00238d24c8d5a924f120e61d49236906f20e441b8030931f08c4a8c417382e625de0f9923484fb049c13e48ad8a02084a447c54f07b520c6418888f115a2294457887d107207cc362959292df54ac0f3494f87d259b41f7494bab524aac15447a78f4e57c2497c50d0a023f6a458c4ff2c3902fe01f8215259e02fa44cc03f2819225610696609127183c164482385060b123e2d21d03751ede01e819f018d1e9e19f94d68f0f0454483478186ce46fc9c74207840e0274371476b8216542a370c50b2726582a353c1250872170420b46a3808e01146fb457b8a2215ea06dc3e100a2036a350d3a1042918b60fd9170879f07ec0df41d1895606020e7c7bf0f55072619e859f0d81069e193963e80e3073c25d84b9034e12f45bd81cf08ea069c03885df0d4e12f40e481d10d4212ec946862d090e12345b88af716fe269c16b83cf2aa618bc503813d101607ec9128189037e1dac5be830f2b9118b625e81a7251a2b6c0e786e109121a8c94680710c5a07ec91291f723ae062449783b70d5a1acc92984a50bfa106c23085130a1e079c1f780d701aa592a33dc29b223118b60d384bd0f0218b433d89f48f03069c25e89908cf7073c370848900e2069c2ef86a7097a07240e886a10cf62cc2370c1a7097a12ec59546a38d46069c03886e103f647dc8eb8189125e1ab425385fd09be44848ad82a503791b86351928d034e01c42ef86a7097a07240e886a113fe26745a78ae90cf62d52351c1cf034e12243d3467b85ae0f3a316c1a7097a2ca20e7c071039e18b40c8c4b70a26130c26081d50db64b940c841cf839e18b625e81a70972452c57c80710bbe1a8c0e486a1294a13044d48a090db61b7c36a8b85170618b45c341cfa296069c03885df0d4612f40e781c90d4212dc3c084e309ca143c33d84c303aa075c26081910d5e1ab436d84a70f0e106c370847107de1edc5948b3315b62cc4ace89908f6f0ecc1c986768cf7130c03881a7097a52944fa83b300f6452c4f484bb140e177c35381c903a21a840ea894b0f6e442433d8899141a546c23e8a048f6f12eca5281a7097a281c20d80710f02069c25e94a513ea0eac1d9806d0a1e139427184c10d5a27fc253867707dd1e1e25b914b034e01c42ef86a3097a073c0e486a109761e1a3c0d4a5096e452c0d380710d4612f40e781c90d4212ec3db87c515ee281c5c08b710bbe1e023e2c0710b96173c2e6846f03ba12923dbc4b700e211fc2fe478796e22bdc5c087818f6e269a370cae916ae26743db8b4e8323129435684c0831b06440c6467780922fd21e7c14108fa554a1e0c68d0b050e5e3c386768403197404484a6834f0f0403882010d5a1acc1cb81a70db61b5437084bf248e0f3c3c0848708ea492c2ef86a703921a845928ad92a064eca3c0d24b09762d945ac8781155206248669219230a50540de801901ee03723c0c4bb16410f060d3924b04021b8436a86df09760f043c08b6315da2d9c03885df0d46072435084bb294a267c501862d85ae0c5c31691f92b891e061e081a72496080436d84bb16c90f0603882010daa069c92588230dc2177c35181cf03921a84a5289f315b22c9c4c787b7163d069e10086e1034e0f0425c87c51162121c3c047c584021b840d383c1097222c437088230f03265c16b8ae0834f12e425d81a7167e0f0425d82010dbe12e40d38b9d0dc22c2c31686d50c3a0e5c03885df0f0211d43e285fd052e143c60f4781878212ec10086df0972))))) (q (q (q (ReplayFast.packedGroup 6 0x82c428885315ee2092428c155105d0ede1db816f10d61a6c2bb885e904b21a40ab882e8ddf073c0738335041e082c37987632cb20d0436682cf180221ba34dc6d5240d0ede0e78105076d13aeb1f84eb0622215a275c20f041a05bc8d3963f10da220a25ec1cf076f093c13b42b584ea22aa13dc7630e8e1da419a80e703ea095415a81d2846f07ec3d1416fac7e083c42b88730d9221440b7884103de47643b287f1046e0a9c154813d0bbe1a6c435802f10aa19440bd81a910c908de8ec87630ed21d9c0f786c904660b3c0e784f5041e139427884eb041a0b7c1748853105e21bc0aa86030c5e11ec43495912cf6218c25e858d264e4aa40bc830510a905beb1f887310a2215c364816f059e0d0c3b382df05d2214c417886f03e618bc23e886482df21dc42a963f10e6214442b86c9104a073c107820b041a0a9c154813d105e0edc0f98c01068e214c3b382d102aa1c547cd8ec31e5a3dd40b7827b046e00e43774877841e0834051485190ae083c1068851062e0c140c3884090eb083c10582e318011e2e3c5932e90a3214442b48718da648ba428c31310a9073e428826b039d21b6420831110a9219e0fa95e690b3216441341cf90a209b40e7882710c6100c43648598806218a0e7c1010b4222520c0c1cf0301074630381d0909f0504a44484d8cb21a4a34dc4af180519fea9c928505e500be0c9802e8b37166c133467d8cfe1a6c33e462f8c06055438a8751100a05c4a9c862f109304f4941484788ba474a41dc309060a20de2ac9460905b18cc31c86c09057112421b8ffa9053182c295481da35e20745f28be68feb1b24a16834288571104215905881cb10f421d842720bd00be107820d0cca0c32015d48d068100962078fd4803b039401780250056007442e47bda3a206ea3d8c1f3229a524236ec6d90c8110063038c1681cb100407244f38db2190a277c60f06c5138e36895dc88d71adc34944578dba1b6413b4401891a2fea1b1c6db091a19221b0c32f02fa4f421afc32303ee03548bd435d8c1e0b2a072c35f06c603941ae86d506c2121c604436186ba304444d40e586ba30448fb846b01ca228c42388a5005e0094015801d106e05440a08c1281cb0d74608845723ee211c0be846b114e225c45f8871005e0094015801d06be0d84200954307f621dc41580e5066a07b441b81570f6111ae45290c108af13bc1b08363110a198445441cb881e115c0e5913e86bb138c45e88a500e22f3c424889d06c60d8427788890cc222ec0be864f10e21b1443f88a508d60d741af883b179607ac27988b30f7a21e4414831705ae487ca7e47bd866a227a279c1eb17960d7c1b0840107f621e407283350fe9138e42687bd09e6138c2fe802f06ba00741b1884f10b210bc4164859805e00741b1909d0892054473a484f805e00741b18447086a11340a88e6e909b1ef442c84f309c617f41af836106c621340fd9225098e1ac41fc884f07e641d4217907c909f594445147bd8f7a216427984e30bfa0d741af836106c62f4c426906b209a417c24988a9116a2f84b28484d90e2178443347bd90b213cc27185fd10e20d741af836106c61ef443a884d0bc2213c46184ad20b2411c20783f3116e2302426c35d06c641ac82f8493109a12c4461487589e6138c2fe84ef10e20d74446888b0bc212ac83547bd89e6138c2fe84ef10e20d741af836106c619843de888d110e1784826485989e6138c2fe835d06c20d8c43a904f20aa10c442c487589e6138c2fe836106c621d4843842f10b121d627984e30bfa111c42cc35d06c20d8c8289085086a4232422c60305a618ba418c6b50d2520b60a8919a89df21c443a84f309c6307c2fe835f06c613bc5e9882d114a22a42f0883124f2595c4534831905a229443a84ef17a622a425584f3183e138c2fe887108d600bc012802b06ba00741b1887d106e591416a813d17b60b94418482d983e2f3c277c87110ea1b14277846b109221149468859062620b416b81f329ea55ba0e8cc17039e074243ac4ef183e213c433cbcf115d13be60f84ef10e9218625081d50d5a131a3fac35f06c20d8c92587f507f222fc2c390e289df219c18a887110c2065427984e3183e17f4175802f06ba00741b185e102a2394419684e3005613bc1ae801d06c209cc2be827101b20faa45bc7f5116d30960f995e698471b3416b9506983f3044430487f90e20d7c1b1887e98230d741b08c1107d1305e207954890ff1804301887e982b37046ec84351bd5304e1af836106c639941f98e5e982300ac00e91f723e20362607c32324a122fe25d84b9117d26de18a91aa908b0d7c1b186010c06211244fc58d278d20d618b89b68f6b12141b4c7b506d111ae235889f106a11e444e489f88ea2fea235c46b08ea2fec44f4c0da6025962235c47508d61abc1af83631813543c2364c038c9e1b2433c4c018c1e0b1a5ffd0d117d1028e0c3830480c3028c0304bfd840600fc04f911697f70d741af83aa97f300e45fac50727112fc61f8932e93d30a0416382c50d6a27a25f7c4ff295e48ec9b84beda29609da5f5c49325dd2fa628f919c97cf39f421b909697cb11d4b1b4be186be0d845e8484b81260eb2414c26b04d220a2422c84524f2212a44bc36106c6501a448c281055120a6136882908022244201889697bb123425b44018b42) (ReplayFast.packedGroup 6 0x244a8e0c6c1061a175430d51bf85fa02d49e451b7849e073c19e868b0ae215e4b4c84f6a35b1a1434586c0a34718dc31f86c095472a8c0f35169a2d245960b69164a07b468c81e90450c4e40e281ec6250c5240f280fc625203d46ae2c1865509ed158e2b187da8c97192c7e651a79172190a8d1cfcf1f96188c7e3516ba2d6401a89cc65b22714676056883b0489465e05580d8a2eb170c31187f8a2d705b40b38e7aa2d332240b58d00a2cb059c724515999ca577c7e3514da5ee17541608baf09ed192e3259042a2874bdc0f3888b2d3944e62fb86d10d21280e45e8a02a257077c0ec81bea2471ad43568642985743bc8788c2b09b5446e056855b22f24a541ee51178a3a3cea889c51b211940666318770a02f406480f8431202d4396343968ea1af140486ad371219f51643f050c580a20f9406e50c19db20fcc76b508d89fe52e2843c4ff28322dd2842c05d0a3a4e0282cd5b901b9415627f83f321ca0daa828d41b0c8e143c45c504f825a00c2826c117021e079a81bd0371aea13ec6b950378a02141c6f6500181c61a3a7cdd50105553d7e0c684a49e1f008421244a18cba128257ec03d0e1e1c14a5b4aa3826205924ffd2fd042125e6551897913fd2ade57e82d1156d1ae635c84a69ccb369c60f900c9caf3fec0d08da29ca700fc8918ae3807e4fc256dcadb08062b8a728c55707b9391e33985668ad3150c2b447098cba129a0a4c125034200f45ff8709029138d60c78c65831600c2631d0df0995317e05b83da95630b4416b8ab098bb5264ad348a39146046a62dd4212b51316683488391a79315e0858d0898ab0e8c4234c539136313e07c82669897095c559459983be44e4862859907fd192e7278d0720524d0c325872f06b63b8a2c2c4fd0b0931261f98404988f04640f34c45aa3210823b6c44d0eda4594a554c43835a079a620cc41188639d42238e52988710bc2188e5c988357ac7414c3f8cb60c8434942e3a63a0b8c88c4c3d8b2a0ff439f9556914f11f48f143d985be229a1ebc3d907ae155c2524c3b987630f40b681691bf130f6650816b18fd30eeb008cac9873141c10944b383de0c4425991ac986f0fcc02f8c5f0811030e5e9839c8023004400280c2986b082c34086870ae2463427b47f989fa1fe42f44b538db612245a94c31807e00f46fc40c1806e042c06041978242065c0a44c2d89a20eea615c4d509a60eec0058386985313541dd4c27a5ba510a05fc19f017d307e8e5803f25b9305e28f84da904317044104c138b9209fa608c5091ebd30260859508980700e49c84c01804e092a0a3c123028d2ffe878879d281d2fee0b5919688a311445f2932925712f9e5ff872c97cb11447ce4be18a1658322f5c2130e661cc43f787e70bd613548a947af80ba242a22dc7af08b52f6e249843316b5251e27684e10afd221637e890a90d700549cd486386721b5432d852090bf1a641bc801509ba0e7240bd41f128e0c4c4a4467b854219ea0e5c8170ec220543d681ca90bb16dc9fe48598ade15d427b48538bf217c427b4827836e43fa410c50d008e10d48e044bd85220a6ca10401b897a05bc19481cf0036093c13b859510e2217a25ec873104e4a3425e85a510be006c1f8816f061e48949258857108221ac0fa86c9068e20d4257864f0ed21d948fe87610fe2126c41093ed21ae44d2395c6590d1d191638092d284f71834322417d88f65552017c34b04ed006e0be84bd02de00bc19580290036036427a802d004600a4278801b10ba217c25b928f0aee121c0ea83ed230a440c1ee402fa44a209c017817d90b20b948a5827311421234442402f82de0cb401781cf01ce0cd427284f110d62104439886310ae12e4327817d03da47642c686c906c21d8c0a9872b0bfe09ec455885297a701d4a4e4bcf8326199494a842106112f2e45e81bc95ef1ab49134ad181fe00c250bc001001a051a394c729070d281e0928416935702acad545398d761ac43214537819a046a265c539099614da485c03727851486290966a9187434494d86e3049e4f122fad0f3282106060c08400803b00742fa48c1803a26aa100c01d040119de00e86768cbb007432e418d803a06323e2c01d0f8922fe00e912a917b007490e48bb803a5a1245cc01d2d1122de00e968c916b00748f348b3803a572a458c01d2c0922be00e95d691570074a1a48a9803a53fa0c2c01d0309229e00e95c0914b0074a4348a3803a4a4244fc01d24fd227600e911a913700748ba4897803a48e244ac01d236d223600e91a281c70074071488b803a433a0b0c01d02c1023e00e808e8063007401844f7803a13da444c5c32565221e1aa8b7500824562442c16f064e0ca427a820f005a139400d85fd2c55220e252894e90ff0784360487d83ea0d22215c43d085521e603b8ad090ef0b8445c486d826a281a434c509142d219628688b081b702bc06d482382b6208a2bdc3df0af5215619294c490a302b492d43d18b320f4207cc01d049e073c07c4825866653923a5c1eb12151bce2e794148ddf1114b1444eb8c124a4a1a0c2d129b50af615e876682df0d048fb816e876f0b9413b434190820d0441391f102dd0d06b1f820f041a05bc8d38855076e215c275817d0972073c0f680e7066a209437981d30dde1d8c3a5875d10a659641a091130d3e0acc12a4825841e)) (q (ReplayFast.packedGroup 6 0xcee19d860f175d572eae58ab2ab83011cae05497a9ce525c22490b2a34f1b448d35521aa4228fa994c33b26514d96180936505214d6e269935aab9749a42b553c7855e4f1c155557f8ab2496cabf824aab93418c73c844d21595176020945cab8300fc0218d4e831705bc05c818b22f1190635a86ad0c811d063378740942b10bc84b49df8a0254220c5c18b006118ee4ef8a15062627aa31ac63b0c6956ce270857cab5f02241f455ab914a0ffaaa7d06f089641a20bec6cd02f9184e16386130bf930d62bc8c3482fb0b5c0be41cb8956072a030c35700c10d860f7836097831b145e047c582de1f129a4c1f32a9d13660f584d884c309849a4476d808a1db20cbc03d032d30fe28393b8908b1b3442244bd8ba212f229bc0f10a6d0c1e32f8306851b056c14646d78dae30fa42cc85904ea006aad0c091011a024c00d8030a49315cc2b68275003613da606c4bb24912ff60f68c0c8f0314243c044b986b22ff21b0c4b906c12f0616a8bc0aa9f11dcb3e418b83165a2a26cc15709b1308e23e8c22979b0c945e64a198676286244fd57b113d551e446852aa45f553c5265061aa8e291a741cab307cd395621d8e82970739549178b829cab4184833844b1ca93a0e2208e82a7bb0b24abd888aa5a34f7410582c4a0bf10cc968905e916b55ec45a5593936a0b4455d430785120c1a9f8d3f1242a44d2ac8c5d106110d160f786c906895626454824cab0f4bdc572557f86060ab2967d699094146a60b0846e849b02d4126519ba3364b3c8d48c40912b15cc369889501c64842ab9d5951441266636992f704162662949d2930d815526aa48956a6cf013c9b3555981960344018552baa56255aaaac1ef0691553e4ea8317152128f61888a3c892f07cc366834902ae59f4300849714f5553693a8170914f07ac453554992d20c4c4aa5547939e0c5c5435541829a053c018553f8d9a1b2454851e982ae47a2a95c969062e250aa94c1f701aa046aa90ca5f062e271a37cc6f91dc9541e6519503a60a33e2a80c6cd068509f6686827d19ad309e01f8c26a81b22f4a0654ff8b22164c4298538a9fb4a542109392a31b4bdc8c654fb951629faa7bc1b1209953d6ac58a54a9df297c51f89c7106a2962a76c5b91ff2527aa72d1d107da2acc18653bf87be4efaa6dc4fd2109535e0b781c10386012c45e439387220e4c91054d1831a128a35cc1e10d7105262198148a99b077405d888aa98b22f44b7538185020c1240ec421103918d631a9380a9733f0c6728ec32a3a3f2aa5bc50f0bf920866d78dbb1b6620846b24829874e20a2a4ec50f28f5526601393fea9170354a44d1d12ced4d169a28216a7032ebc4294aa3a3a207948a4938090db21b455148af915e2b5aa43d10524ca007c1d0547bad1e17f2a39c0471ac54d6e27f935b06cd51760228d488c2b1854295545989ee4a4630a929086fb14441be535983724d629f3c51d29de4f9aa2bc5012109502e357940aa86b139c1d05433865a0a04186542dad222dd2a0fc0471665192632192b70c91503e280940ea83306c417c832ca81f00e4a67535985324d62a06ce350659502626e84e90bf94ff679b8fe91fea439e2a490e6a7eb0cb41499392a1cf029c1f990e728954cb6a8c848ea647017c02e8f3a955715643604951902e25424ccc2291555260e8748be89303260c4cc896d05a62602572d68f0baa0ab2555c56d0ae6038c9944a9b8d0a15342c1498395ca0b4416b8aaa90674cb454d883313052a6e54d9322a7db153c1fe53dd8c2e0b2238bc1550e2e49f29eac0532cc94f4605a94d0a7674ecc196533b816a092a286c5090a1a4cec79053cf861a197c9414e83a45e3a0a632cc65228526ae02789aaa78f0a0419653c5815a53ec965413b85260a7c09d53c38c320f625d6cbad22314a9e19c86c12223444495353c18cbe0c329cdc6b5273544be89789a2a76f22e432053778da64ddc36053b385260c329d0cbaf0af946e68dc86430c1e08b245fc0cb117d0bfe2ac82fea737157430b53938cca53da8dfd1bf0aa2555c0f34f318a3a146c7985391ab720382278c4f109ca15f29c4d0ff015a0c8c1224915803e24529c0cbd307414dde290839f0c22225217fc2ff048d4d76b4c9184a6b30c341965351878a0ff25dbd227176e0e726f2cde10c4a37929a6c6b505f60b32400c60310014d269ae81d92aae139cb4e533d8ada1b4c2b986852653185c36053278d6a0bec164530d90a6190a980cbd307354bf630782e109c54be676383f31d914b7687a8896a5a74b4c776844b1de54b4e224844d1e354b462248c40a59f3104226919aa5670a1c18652a98a9a4a9e32f84f6a527484430a84f6a5230e442955285ad0e0c8c87f52838cc613da93fc33d0a4245025c2d27b1709177632e85dca4a7371c3128dc2886f10dc2268ddea4a3353c6ad84351aa52ac66d286231b512a6e55882d51535491e9349436a4870bf40d8832ca47f48fc224844b1fbd48fe7ec844d201d48e62238e38a45f110c222843f20d5489e290839c8c2f185c30984f6a443197490fc18d094d487623191b292eb180c4ba521b849613b414845578aae1b02903c47d2add47e63f7938e85ef093c0e782f70482214c15551e78c6a18ec36051e58c361b028f1c55109ed245601381649227371c6a7844b1b81213e46f8915109e) (q (ReplayFast.packedGroup 6 0x5ac448c89170966458422593230df112ceae896b109662f0425888da862f18ec4f0881713c61b2cae883170806241446e4317958a24e4189831713b923461fc83fb0d621eca465cdb50216340a259c8eb126a246c486893f095a12ca464cb9311a2232446788d311aa232c23b81d0a15345048d98266910300640298880a12b4ebc62d82ac920b1b2caf393490ece18bc482502da04a40b47c090e71e7d36ee1c6859d07f1315e117852a8d7313a435c92ce96e7315c6dd4b6987024634aae48e391c62dcc2578b6893f722941fe49f591c227ec20189f49cef39dc85484392129546ea1381892cc554562018b5492332464474958b128106d60da81af21ed524e00c951497332e644328ef309fa3bba9cccac307fd4d4630181552a354c06a2a93af235148ce0188ac326a131460fd81ba974f006c9cc8676971b524c9804ac1974e100c5c64939958248ca26cc93d127223a426c88d49427021c6288406929b284c4a65463a8c60212b6ad6931c195b4e0d081a51c9953160a794c49dd33ba494953c183aa4f02ae2d48d2b895b4614a8818a76f07ec0e0424d8db64eda0e0c1c122f60932aeed5dd07595b3e01d804518fd5a5631185e4acd315441068529263a4aa49945663a316509c2748708ac471174210553783be07640dd4b93935e235c20189bc96e72dcc4988403172550967708edd0c463b925d1c3490c5e1d9a568c065040d168e2d186c0958703ec568446b8d6211aa418c6af10612afe55f8ac30c0e2e8a8dad1b5284918561ca8614a93310748c294992a6d581e8a08266abab385c38f96112c0e58222d1d18d0b45305628e86a09423038c3494a0592fa042c60a48e39422238c2018a04859b222c166509d88ba1e325e2c659178927e625884ab13f130566d78dc70f9236fa5ccc8650a1614048374b51942a14045a84b6997322de4201893495ff100c57f4ac1a69218bc5604b51a2c630540858b75289e3d32494cb5116d2100c4944ee98d6e57525eacbd52cd23ba2835c48d09120e6a59bcb3d13ee12bc59b50698216359282bd69923153436acb95348853598c68640e581ca10a2774cee91de5343682d843120dd2f5678d96951dd928568599069086a42624c3d45507b525f6b118d0d0862345a072c0e512fa111c82b497d81ca2854833442b995e042c6b8442997aa10ac8358429213925ae4b5897d131206044c356cd8312128a629c28718a55b2e14a8c5b18815b261f483f5129d59a6223842f1e19284eb348a12a1e743cc5f446bd8d6a1aec35e929298bf153c62f50578862415a62dcc5b25c558be29084f6ac5b29dc5218313146949460d990588e3f58b438f8e71086a3962600c5590606300450446918da62bdc3484437886e49428c1d431010d10de21b962f1b8d32de02e851d23052cfe6828cb7167e33e2b63c6270c5237bab62c26d28c15b0e2b386f18de230e2a65c01929955b06aab912e8cc34e4c5598660aa2f1834a8b56bf891a0ecab5dca4112b627245368a632b3a29aab5bc4632c5528c651f8a310626297a581c9eb160612bc58456b191c624c4257893495732ae41688b06ac6f182cb1b4997a30a265ab57d4ff0b715a9e4a182d11381445e28d9116aa3f547c80a86712019266e573899b05a22ab21cbc6c9072d5a5e55983e8a6c34d844ac5691938e0c5451852d988ba2b2291fc54317e917d62fa943ca47348fc71792391c7d2aae96c8aab2905264e59d899305ae2b72b46c54322495a2e05983daa99b078ca66568991e223fc16b88c6ad0b4394340852124915a061368ab2a9b353644af480380762cca315c8030c5526764ce8ffeacff3b1c7518e8d21ce3b22b3ecfd92cf74c147665183a30614ca9aac2a926aa0aba3bdc5070ef53f5e2a18bf8986f042c61b49ef9fae4c14765497f9f824c147614951820643d240bc81712a22634188897e93c7278c4f756759fe6188c7fb42bd857a3092b35c40312b9483e8ca920f22f103d60ff80f4acd311ec50754a3ad36528ab30d185252959662a18b16a4ff46cc93f859aaca316b4265564b8372037ab22c6170595528ea8c83992946149416550e9a7de43a42c2563b8bfa5862b18c5a12c6158de306839eac630404133562b8d82148430d4c33802a30cab14c617058d0da61b48480ac3b07642cd4c45988a4b8a864d56928aa04ac094904d24810d3e1a7834d05fe4c6cacc90c90d820b0c89740e1815a03821c9c393231d584e1b980d300a917b605783e68bcf17b426785e6a8c7518c0a24ab1956236b2b07c0ad2b63096cad855b399e219b467a53a5914a0fe24f7c9ef15960c5458d50eda1da576a72ace5517052b3e27695b28c772b3c31d93a5161157c6af88ed495fb068457e4acf959e18eab04d60f2c115836280960b8a3a51bab02c50b216d5806877943c959b388c7088e4321ce391218bc31715992c9e59385b8abe716b47774b5d95022d3e52283171399249e5a7892708062d72af8cf7f25be36ba4f7c9e313dd570e2d095c2abd74fec39f55df871a0f0c27b55dd8e7e46caaebc16f03721bd226cc40f09b14e6e35d939a88d311a423083aaabab4a44071519b90b2417e2c9852a9883466c620844b20bd574e20684d8933f1b6c4cf554f8a1e2ebc340857ca9cf1b443215497a9ce525caa7488383aa220a2abc5530aad479e2ac855523cd) (ReplayFast.packedGroup 6 0x29140f082a12b0d078655d85db2d32175c15681e1276516362ba83ad070616dc2da826d045e09cc2d288590bfa0e34292858d152b2aec210841d055a0714a1c458d960e2c0457a8a9512be4bdc36284bb0c0254d42c6833510ba1eb432687d295775824b088039158d2a7eb5f8a9e936b2e6c4da953517212a7e1d983ad04e60b3c16f8a9f053e121c55d5235aa9a49da372d3230dc92aee09e847526922aeca9f927703e648d4aa6527792d2259c46389610bc249da9a4c13d070611d4372895711e207c4991ca2112ae29345e08a4e8dcb2c04583891112be055ca9a81f10dc92a7e9a594b705be0ecc1d6826d04e6121c9af94872696186c1c184750b6e157c1679225098e07a40ed885d0c9a2a7c9fa841d18820d1254fc2cf055a09e4b658ba3153d2aee8e28ba28c5f47145cd8935136a2aec366862f0ece21f28e2c1f303ea233a5d1d53f14fe28945d1895e9c2f18bc3b34ac79732385a54fcb0716022a7c4af91c52a6927ae5838b09153e257c4f5867f158d47168e29538a4a3037c0279250a6232ebcb174a1597322f544718039142a0852984d24b0741115602a966282e354ac83095d102e21c4c3d4953529f61152966d4cb2ad123be47b88d911de240447f9595118d385eb04871f2c16385a8f1c54d2d6e2eba4c2d6992c552526a46894892e325c44c251c188663f5200ec01d117207228a6d18d0459450e1d183fa91cf12ac473452b8d8214ac32e510b917213ca50ac72f21be132c214c42914292d665ac82aea12b39346fd8e2319123534280876aa09f049421992c09f171bf400680849b8314049848534936308c41d949a5934a26c420188ce92a351544a8815088573704982842a9b8334440858dc09d07014cb0c4c5d813a027c7c54ab798ba21aa54eca9d156d17ae33785ea9cab11d472a4ba7a6222e9a62bc0b526c9303616b93488c2b167430a4bfb8db6545a130c1df04c109962aa8264979f083c8274b85841a478a15ac2b50035228600d82751141125e16b8496918708144614b51a4ce3a0a19cc339238118be16a862e8a6313f4298472986ae1ca25a7c20b22852a16107914c945b110c5fd45eb8a0617aa502c333181908062878200924f0b3c5c24437862e10dc493851106e628b4b0c82e5045e281413b4a2d862e5292515d2010dae5112502c4b7098615f4a22961c924f0c5ca5288092c3202441d94883871e48ca418c7ef0bcd1c5ea8d84e1231511ae0859506862f0c5c00d84370af21b5434980e310624a3c0eb85711156195432d846b109a076494693550e2e0e8c62b471784ee5574117838d04ce50dcb4383e8880f33dc2188cec862f58fc24384370abe006c13b8acf299a0c5ca22825709f20dc488583e9017245e45e7841d129e0fc493483a7046a0b3c38b8bd5260a48b410a87350e661ddc3cc87ef080e28145a84717950229ec32783459502273453d8a45169e12bc1a24317803610dc243963f04ee533419e9647062e0f941f180ed21921cfc1d096da862f2b3cb238487086e58fc00d8277299a4c8c23a8717059e08cc1179631110614441d1837307be5904abe90950942099c0ef830b062d220eb1f8277045e58c4aae960707421ac435b8015003e131c84a88828e2f11d41579355124e586409e94552842012c4a783ad2c620e0c10d8a2b122e54ac3d389192ba259f438b8671145928ae3d38a2b29f64b3454255eb9c2e5824a279610a6470b7c99193c6a99b2b3c0fd91d72cde060c35686b1230a03e4af59445299a0dc41f480cf2d0e5684018927100ea0eb2af5d6732bd6313c1179354953b0b5c54e438f871e4e62b6ec3e907460fe2493c3732c31245e4bf8927260a245ab6dd55d055d37ae56281a50346352a6ecd51d1a0535566aa8deb08723762629c28918a55b6691983a093ff00fc4ff510b81da0f8cb2380ad24ce497c39f910aac0f08cc13b960707595b5e13b9675844a099ab36c0c903c649aab31d4cd07d157ae1108c4eabbb08bcb188276aa6356c436054cda2f202e455992952cda00c41c792689b3715c4ac24ac59c5a3f240d08d9a911f430c7ef4437886e223c8e694cd086e2b1444791cd10125862a66c04b0765223eb1f888e9803308c531488f890e4d5ca668581109a10dc8fb9455111e30cc8e68c012a620e84aaec233075954c639f8276980358640258c00a99b160421b91f705be4c8eb0c804b1da5407ea6682c8980312ccaee8234924f407c80d4917922e3b92440c5512b0a480237cc2332c3110de2c086d5086e0abc16f8947124e1444a01838111021be45784b97972e23da493c43710120aba21bc2af05be4d5c4a385810daa121c30d84370a220e042bf888106722eba374cc010d8110de4a382af26ae121c2c0884d083a0b9413b8233045e2e641d691f701be4b3c1d08057124e5824b0886e9086d4b3eaf59630972f29bc2018a7c96ef2e5c499840316ed458e85482769da708d46d9c22104ed213636a884c97cf36749878d6284cb0994aab4ac5a3ee16024f1c2212a312786118953093bb18942c2497d97ce084a48cced3260a3f7a35ec6af0d79245e3128ee0921b14441d94905a5520c2a471c97d22c5237630b88aa91b759d47f748c9a01e400c311900a8df3075426444b3875a4c7411a4317862e40b42598b730c7610c4471463b99fe042c6d944b39192)))) (q (q (ReplayFast.packedGroup 6 0x35408b810f017a041442b84872b7e57ac56e485781aa02f4a7743d7855a045c08780d5065a0f848cf80d3019a02f408283d7041a518489784df09da058486c846107462b744178cb9167e41f478d90b32a3a3502417c82f12d22a445278c0d150d20be25584b113a10f5e1f091a50d5a0354196919f01a602f49d981dd29de0e8c56e8abb108220bc43988572b3a21ba0c9c27514fa292c5148965151e180c0f985e1276905e68f883d704d60ab417282df02f2064ca44885f0766474456b81ff234a121c3568aa32766139cb60485f874612a203ac07502c9064e08b810f055a12a424383a3032644b403a816524e606c66208a62832702f419695a7272e05948268193083e31045b08aeb16b620d4500417987ae0ab40bc81b100aa474456b81ff095226d46ec845d027506c60bc83d72bc2217a0bcc3d7055a0b9417491f3017a0c3c8d284a90d861ac4536817929be06c4921801527ea2b948af911f09ce0e7c22e8c4113ed2b961cd845d18822c7a536d04d1393119424743d7a3e20f5a375c5ad21090f5e117826b055a0b941748a512aba1baca4491d107620c3caf094dd234a121c35683d7094e2724535895b14ce300452046eb855a043c08b805129be4f140288365076209d42c08105234a121c35686b107021e6c27c84df09c24484a0a84a714da2b243758d2919322f6c69846eb998257f4a278ae50dd529b613a810514da31642d68a6898b33c5c62c944f1ecd33066608f6d1d3a54747ac4f07804e0a1c9e44abb9576079a533c9c914c612b45334a6d94c6299c2558a6c9d9b59dc9d9434194ba288c51f834112b11bae6598f191c163c0c7558f0b1d7e00dc3754b57aae2292a553d63d2c8e1c2207bc0f301ee50d45ab446188c250523a9c753149d1b9e1ab805f0dcd26566c3851d1bd925b678783a082b32a9c4ca815912d9399628e821e9c0f1cac728868e9bb34524ac788a2997341cc69690992a3a3c1a40ec81d05552e8e99d8266971f2e3c7714b7faaae2dfc4d14a2f9e2216b4789487f8a420e7a24fca2f093e42dc2838f1e87af03c45ab83d709be13b4995449f9bde3e5ca858f1e816f02dc24f887e96e3150c5b84b9188420aaa4c8c9912231158e27d85ad0ac644a25c7cd07208654748144b8d80ee08d256eca81148a29ec41a89cc900329545118a3f14ba271c4008a5e93ef2b744fb8b3724452cfe21c84311c0e39fc64a951d1cc1143628691469623082c03b80309613409481f8dd91dbd2c068108cff1db6547481a4ae595922b9485b844b1d092b964898ae50896326440f8e0a95cb3c846a3951d21052b2669f8f1920f654748584abb9316503251ac5130f2124160b789048d173f644158e3888031eb420045a3a5ee2ebc2d1449f893e0f6a188ca4313960c4451a45a38d161a148d6825f0b452a7e14d93ce860302d4a91830124352a5635e8472945f244c2d68d472bfa207c79048e3a1f6238a510d5ef2312548250ac8812889284eb488a5e941f474c1339631159127c6284943a936b47440f28b8c931b01e4a0649858d6a1ab4aa749758c52567a49cd1d30469178e27e85e29263244c78e85031e3d244e28084fd09f63c82471c30709ed20862889402902f0854afc96048bc7188c2f147d183ce548c62b470b9cca3b32317c6032b99175e300897488ab1df43854171846605c2215d49923690cf60858a1283c313fc1b3417182e2006c17282df05d20784215850f0d0e1a042f982771012557419e889b2d6e4c42215c1e102e20ba4172843705261a2c3428325053e0cac26384c103b6121c11782772aba597c5cc824f0a420e8402b801f01da4f2485d8b97292e10ac22a858d042a1cb439a90d10e0a4a6c7a68cb91c260304791458da5a637f222ad3050fa2042c8a2442b92264c14b498d7683c305c41748acf296e20240b8858105d210dc14f9647159e0b7c172801b08ea121c11782772aba0cf48a081e123ae07ec19186b1282a597cb0383a10aa2520c010845483c30e0c18785812c8e2b3c2af82cf28720784925873f083a0f8c620858d0856244449a8931238a47ea2c6cb0314fe00ac3b387ad0b1a26d20f0c3a1003e00840769661129d05c60b883ad0b6a006c0f0839125ee22520f0c2e905be05c42b685770cce0eb42db85b504da08bc13985a523ee037c0f0862f1732175c14f8295109a561444094271466205a372ca47144229240c08a2e8c5f4bd4b4245d795762f1417fc4c703b626120f0c1710aee298a0b8d6bf153e48941d98487075a0e0c23a826d045e09cc2d282cf05be078417f813d05460a7c14a945518664994920862f02e24aeca1384e9261105c62eb8b99291a1b940b8881790422cfc085942d2be105c60b8927524ed1b965cc8661142a2f5447186cd12724c1440b945b1e7118bea4684750d920d243b38715246a2e8a2ebc62f173626d418795972b890bfe91285b70b6a09b4117827305fe13a4a4392f70baa2b94a1c865f2b9e0c3217fc2df0aea16942af88590bfa149454a82cf291a4bdcb15864d17460bfc9fa83448b1b163450784af171d16368f0953512e5078616f83b3090e0eb41c184750b6e09cc16781e1027a131c0f486e483c32a7c91283b3090e15d41d6826d045e09cc2d282cf03c217f42c68b0916362c444c689f115761804ae941e18b6e16d42d284e9290e) (ReplayFast.packedGroup 6 0x50c4b5446eb806a13ec08586ea8f7f14749f790d10fae449a3a2c10b120504460888c468e070f848834315813a1d1438187e722e6031c18a93b88f57150c2a08f8e8e27520c38947738bee123a3a7c22304ed1d0e13b873b84ba08d2389d3d103791b76891868e8d4b528c93c469d807e4bfc89d460594a623cc2018a5a8b2f142c974821489df1b640bb44bb966218a43138f1e829f053c1ec935488b3053c02a42bd8d62077c0c38ba284831a5c92d967883b712341b18bb9117105d6af7917d2a4104862cb957c81cf2b6c48740a59286029419f8a96814b271c4e284ef03b6273c12085df0626275415e88d9091a029443396bd13a502960ed89cf0482177c4e2831313aa12343b980a509de07cc0ab87670e2a1eb48ed845900f60e0c1d840a589de05d44df81db139e09042ef831313aa0af446c80e703e60cd40ab84bb108620fc34e86a50c0a181c43e87670ed21d8c38a81d30e8e095412980a50dba07cc0ab949123b6048403e807f27c64972277c1db139e09042ef831313aa0b3cb53860f06c6271a189c1f308f6180416b93b48483076c4e7824115690af6ac189c684830ba44e38239891a191a0bbc6430b721824305885882eb076c4e78269138a05d460689cc82eb275417489c713aa1234277826b11b209a44e281f303b6273c0ab884106c6191c4cf85ff0c1627045dc85f710a608e44e689d700f611e43648175062647ac3898241061e1d3c0bb88e2847327544e2824f02ae21042fb8853139a14ec23c900519de01f418982eb04823de411c87430e76437c94d82bd09950c4e4eb89c513860cb41898fc689df271c13489c5059e0b5cb5384ef13a91dce0ed89cf0dbb11e44e641db8ee6275436e84890c1a1b6c0a581db0d820ba48b747738ee6274c36f89c7090e13023b9c7ab1382180c3b989c505ae30943b38805138e121c25b89d7240e27323d5c9c7090e49544e58403095223623b9c773138d1b7636e89c6839b1804327840f250e1eac3d687bf0fa6073489f46dd939a1b744a186b1251a13044e28487181a273a36ec6bb108227544d4848d0b22164c42986dc9353274c4ea958311b226a420189ca935328dc4a189cf13522ad64ea89cd181a2a5a4d4c5950b4226a251bc38b146d2a5e94689c4946f1ac435d8487264926a6ac189a904ed07960f28304940f496ca9849f3a8ea166ca364495ab825172232c03925390efe2a38495140e436c1df407588ca01d24f5c29f2da12476591891d08062c72081c067020526d601b94629357185444a49739672247e5948403123d21ce72a8972905f53cc747430585d2064e0bc89eb053e05bc0c981f7029a053c451419382f209ac117827113d6064c4d58c3328aa49944da830510120eb413a91f12bc2591c42b4305852a0a7c16f82cf04ea47440b783df0a222a9c2af91f10952121c1d1887323a20c140828b09105e28dc1a28651150126d614a829f020a4f544f989b49527035486449f3aa42366caf7419384e205e44f591d1152627cc0bc89eb13560a7c8e88ad7052a0b7c135822f059e07fca6e8b7f07de47c4254810508ea0e8c243819293e70b7c8f889f295270a7c95049eb935603548648178935726ac0bc829f23a24a844f5922b239a30cc13a93572bc2302c42b83ad14a127ae4f58178950f215c1d649f3aad620024f5c2e5053e1a5cb5d49ab9356274613a91f10b0126ae0bc89ab05ca0a5416f89eb02de013c16781ff045e09ac087904d107643d4ad294a5019647dcaac847502c22f4c8d2848f075a1ab43588381273213e426f84e12242462c32994c113a127ae14f817890c7218c42b49b5973219fc4da93051d1e017465149d9a33a061c96549b58cfe45149828ca290df0f9434b467f8cfe3b523dec3e50d1d127e056923082f347c40bc829310de127c06a87bc893f127c254497393e64c145c14905ac8e5114482467f9e72513c67c449f84d608bc4378179052609e410782e505d20b7c167827503fe28042438537084219fc8e895e1093e591c56792651546186c1d6837107be4e844828aa70d8621cc0828b01159a2c2421989eb06861d9c3b4875114f2493c4b98ab513b22a4c54b81f32b75127e0ff848708ea127c4c5c3a307dd127e56b820f020a0eb41b988a3050e268c0c9c19310e62e3c24f85ad0a0626d233fc17905be0ba4172886f045e09ac5008293021e034c0ff8537041e548c0188057017a121c2108279020a262c1d18bd31732315c5438add29fa19fa543d609103e58424c5c0bd090e262c1d681dd07c2128c4398a86957757d477c4a87820a2c244178adc94db19b459e4a0188ea20023dec1f70f7927de917847d2a5521be0bc82e505d20b7c135822f052607fcb5d87bd05265aec0ff820f021e0344a91955913ee2f4c62b8187052213841c0886e93ef083c0ff95232ab22f644c5419384ea064c54649d1820a2c045c7810529f626d42d68192936b3d04682944f1dc121ce5ae952b245e418460689c52ae6293a33fc1052baa2a044af8a25146e29fc33f89cc90df5b2c5314857873a121c1d04179a3e205e42544665996205a470443d7ac8e14442789445279d05e60bc826b055a0b941eb9489065a07fc8e88ad7234a1ab476691bf29c90f5e0bc826b055a0b9406680d5065a0f5c9c9866523bd0f5e17482e504d608bc0bc83d71732)) (q (ReplayFast.packedGroup 6 0x4c7499a87350eee2c7c64d82ab150a14443f98e5c8c233a1c58f8c9b0c22356c2d293710fae43bc9f583f107e62c02308ce0d1d0e2c7c64d85a50812042ca078e630a52184258fc27516522c7c72e4b298b4a38345948e8688cb05b42324b618b5a296a571d1f701bd1846743850117e644ec39a87050eee2dd472e8ae307be1842571ce6b112b08c4571810b19351846288820b0a9e210c2c185b5112a18425adc5010b5a43e458b4b399c1a356c59c82331c1a3a1c082826b2bd2389c0e39200964714045914b3f822a2c7a59ccb1f16634c1472e4b29a83e08c470f4b1f963e3a1c706850104062ca40818e6306ae146c5988d5b25b60f847448e6b0a8244a41f98c2b0fad2cc67438e63009a3834a5896651d112ca60268699163f2c7c72e83a9074a39f47318b290fae43bc8688233046238fc70f8f9d17ca2fa42278b1d1ce92ca67438b1f1cba0e94731851b1c1a0ea473e85010a6a18a41198e3e96471f1ca254b1fa60a383258ec4210566001a584c5ad25ce3a22204ce1f00ba2c242048d5a9613387c28e8b091d12433c8934b09a60a4b9c72e473da6821cf2580cb651cd52bae08594f295cb3ea483794bb1cb126ae13a801b13552b7608594da95b742cc6f781a11d0d18463698275003646cc03b948f0b2a4ca413695ac8bbb18442ee4acda86e02b41f44ab583be07640de4a97a2322a14a8c4a3783860292171c50f00ee14a41cf8463073a4c7c1058639175e13dc2e685d1242216841714a0fa1e243bc02f83f3185a0e1a230c5cf08c1277e8e996312cba283a4e3c5752a8e21624e2d1b3058d223e9fe8f7c8e17457413b46b38db246e221ac435111e403a21ac6b31ff610d47ec46b3a18610c47ea44e5853e08d20a7d2e702e1030ea8f8fcf1f9219b47e6408f829e023c1d4923701aa07dc061806d29ad030e1d4923701aa4ad426f804b2cca46948ad92a307da1ac43cd8bb4811f053c1d49237256a139427084dd0096599496291a5282607f435686b10d66123c06a81f7009606bc87b826b07da0654082814d053e0a64559808f2466446404b924d0186463c4c0870b138a295419b89df138d0cde6d184311b59053e1d4804b292602540a8814f036a489419b414f87524b1495a84e12926012c0a8809500d2019c03594bf09ca07ec9388233029e4d54307932c899f134c267937c8377520c99d81ba94570fe413283fa942b095c11a49d7a0ba41c421c8e5a93ab5314ab649d3852e28524e7c03f267d210e2a78842939b16b476749cb807e576a4e3cea31da24dbc76349c59ef636a476795d92021270e71a917c922b236411f82810d761adcac048298d6e20a48b740b1922a02c24e0c5c128cd26fe2fb82e929cd0c56283803f062a1cc410a49a98a1e1c34416494385d2191a386c54d235501f6006807d0e1923660138017047e313a41fc513285120c641887748e8b21e48e9459986b6059c2cc46edaab251520a2c43f034605122ccc6ed010d1026085957482f328ac13b40079d823ef43a28f2b0a3a001c671850102f21694867853282f33ef40038ce31d821d14795803900ba14040bc824f182905e6003874502f209dc17282348207013446c40079d821024023803f1f5a366441f8ec1081200fc6cc80431c56011c7d68001006605e400d87451e563ef428e8501183616b429987d721de4344003824f11b23ebca2583871f660fc405783e101b6040c2cc81b325b9236603683a5012910263a28f2b1f7a1474760850108123efc2d6946e881310246cc8ec125ce4c147d644099d823ef43a28f2b0a3a1404a378fbd0b5a10247df48438a220f7c2bf440984663e8c3a28f2b1f7a14747608501042e483439a86290eee3edc5ba8fad0327144495a41798e8a3cac7de851d1d82140408281791f5e01940c98409042e1cb439a872f022a43bc3bb90df1b320e1ca258b7522520fc47d98fad1f7e0f7c96f856b1ee510260c98ec1007e04546cc41939f7a1d1479581051d821404421417988123eb40c9804d00a605e2421d44f19c510269828ec082f33b0471587451e563ef42808c1b19c601749a381791f45064e0828ec11f7a14043a28f2b0812338c0c980391f6e42141d185ad2cca3efa204c7451e563ef428e8ec10a0201b498a83a509ba14441ce8fbf07e216b429996b30811064e08287451e563ef428e8ec10a02306c671803900ba020c37f87e10a6a2ba430e81931f4521061278ab2907f4b9c7df47ab80161a823a2cfbd1086095c7b9824f1d8214041188ce3045e3e8c134826b04421eac6cc883f22761cb439790eb21be08ec26885350c3a1d123d5c84304ae08c4671822f1f4609ac3d58e2b10820aa23d5cec10072059c1ad88d90e6a06543bb94af1f5a2e2406d8fbf0f5616b45fa48e38216021a43ec22f0555210e421887d1b323ef476093350e6a1bf43bb822f1f460aa44d488e3020a54747d789431f6e05b404348e391c609da4a1cec11f7a14044a149a99f7a3b0499a872f21be1cd43bb887d1b3214042d296ad1f6e042ca8e8faf12872dd443c91d307463eb2471cfbd1d824cd439a870510fa366460d831d069e3dcc760803f271521f643e822f0551236676080430a024cd438688939f161cd243ec22f10820aaa421c23119c521060dc8c1b21910b861708892907f027c04e8fb318963dca3e9c10b22aa) (q (ReplayFast.packedGroup 6 0x163e31293e48a332b0c1fd4503967e393c6ac81a51d01136e226850927b109461998603287d08263368b6c8143140c2e1803713e2443c804866b0cd21dbc3bc87710e220282075c36d0ee2437c3ba87ef0bd2134c8bb40a18eda30440f5874d297605eca5a85c302460824226804506aa206c07582f50a86136c05087250a322092050c05901421b8a075c603066605540918209008a0d543ad875d0eb21d4440281d30d565194a9280eb0a32169c29e82510b1d315e2d6810b27e11ce63f390df0e712cfe59f81a3033e37a259fcdb903424102405d03f216619bc85847258e4a202ca9246ef967e1bbc2258433212d314e0f793b093e327c4a554b7d89fe2df2621cd4d1c9a2b747084c2b84ea23ca40cd179156620649234c17a1d61d3460b456985da15a260bc5c3165d24fe1ab8c1691d75ac447584ad127d306e06581ad111641325b2c05f16c9178e3118c4d0bc5300695a84dd25e5270e27b80e3175e1a52449c005042921d602187c111264b0a12dc87504b5220634688808bbb05bc4e1438fa5ee4942011c023071d13d627a85dc978f0704942489da5ee22725c5c6d50e5512561b28494826b04d462b4537812614da586c5512379070613a81c095f3013c06c8a3b83664bdc621420f841e314a4e9d57b203d1bd637a9300917f07dc45f438f802a0e3a106c20d2b11233627e96948bbb13a42ee4863a5ee4322385d0f3287918be6b193051b3917fe36d96a484b7183c1ec41c985d253fa00ec873038215441068579047e51d4340801d0392457413489d2803b1b5431e801d0e1507260e48873038209dc12d848f0daa15e496a8551041a300494944d9a996253a188c1eb03da07bc466423f839215e443992d50aa20834600823f234e0c448d1423f90e607242bc8551041a08fc35e848e8623096c2a89267183508fe0e0928d0daa0724600827725aa096c36041c98daa21cc96a81c1091a072435a954f0d0a0c5a0e4d28f03ae07540f486d510e6121c246857923ee07042a8820d047e091c8bc8b8b17ea1cfc1d18863172e51d49e48027083e47dca2a91790aa2091c39f9687251a1b5423a92d503820724b128311080647dc51d85df0aa2083442788dd120618bc9da41c9a2f2091c0e482cf142a091a0e4c5df0e7e11d40e4825b0d8217fc465863b09b22c342198bc708062be226cd3d729f507262ef8475041a213c2f984f7039217fc9eb84d890c74f24013841f28aa025c8bc8551048e1cfcb43857903821a4c4318293217630ac5cb8c2d188e042c1018c59193610c42258e5f2a3a39c264dc409000e10cc09186e720e9316665c8c5920fa54748594c598a1610e440f805f1cc1311e6aa8c47081210cc6ef4c478862112c6a94c2da2c232542048431192130ae5cb8c25ac3e309470684331e193096218844b1c0527ae6bb8d71086235b2431d3c9004e51542a8824725aa083412d9329141258e2427c84f119908fe36a857925aa08fc1ef8ab3075a14845c2886304b65a62431c57925aa1b5411f83df075a14841f180b9251e075488196c9064a483a11fd28d038209dc43981c110c60fa41d18373251e07640eb928d041a08fc4f5803118431d3c03c49eba51e07544f54863a3ee499c05695b701da1cfc43183ac9803196cb43917918024f22439c4b710e527ae0138f07283a4f22439c1c1288a2434288850f09822fd43568c21249649348ef8a1513d621cc4b94c21a88a2434288850f159e30848c7887314a930860728a54838309ac0e04bf5ad0e58d24b6c45d12d907062a8955724ce07045fa94dd0aa20924a2a92010466071a562cdeb158a369c0cf8e38838309ac0fb855124ce0704191920097eb2fd4049850f0aa2500c08a826b183709245598c01802e599a440d2d521ca174412d888097eb09ac5fa94750a1e274a5faca1b0a1e511496a940321ca30d411a4bf38daa121c8f24bed8da200748d34ae395c616025edc57901c64a4a5dacbb921b12e8e02683a901292e7e28893be943b0c3c0e18b5c892f29bc4af8a45143a29fc24b8a7895e716b45fc4aef8066036485d43958b3a0ff40ec87a307291b1e36386cf0d922db2363caef0d8e2bca5c7d259055d2c9e36f8b26872b16748af83fd0e7e07641ca917117d90e562ce83f9072a36ec2474b8ba90645e455383ec9707143c2be4b3f8dde39da59cd16f173e1572598c049022a3082584c2ab038e4b8a204ce0d08122cc244ac039042a513c39684032c01102644a8d5b08122cfc64d4b018b5a0fcc89b85b30fc922562048c9b112a3a2405e8b38912b3a1c2d68e0d0c2314048e58b8b162d10265808e890c2210244218e6a88133a1c70693350e6a1c142048b09112a356a5b2c09f006a042c50794e896033a1c5b28b011c7d2d9674384fb1612356c01a8611059e042c2d694cf1706398c1d18b6096132d945848e86960308bc5804b839cfa3a1c3088e3f0c8e18a40b689ba96cb184452d8e8716ca398c1d18e7d1c1a4cd420485010e5e437cb56822f1c7d2d9674390d71c192c7e90a91308c2318445988e0c8c232d946ad8b1f1c4e184474485a504da2acc7358541162e38325b2cb1f1c4e2ca613a8051015a489406c4b1f8c223a242a18b1f193616945fc8e0c8c232c7c64d8e870c222c062048e0c8c2309b47438b1f193616dc2da822f1c1a14043088e630a52) (ReplayFast.packedGroup 6 0x2abc00c815d21b2121c50546ef9c5a1bbcb138408902f085c40b4e27967e47c4aa58e2707be09dc39f8b969c6b15c48f8801d04960ea4a5f4e278daa131c0ec8b3f025247c400d954b0d2e1a3c80083250cae26fc125885101720fb23d9c7b32b5526fe13b859f8b3e59d21cec27705be59b2094c5790a2646644df91f10af2144caa586d50d1e2bdc13b84c703ae1304a4091990e560dc426e91f7091e04a49348473073a2abca6583ec8253552c2bc85130d2e47c436a868f15ee09dc26381d902520c3ca40919906e21374713944d04ce59b4715439d9ca2007c013839d155e11ca716c6ef1cee10242188e6c825347dc1bb85790a261a5c14c86d50e5613848c7868f0cb60c3c8cc837109ba552c8f892cd053e1b74a2a815118664f74094956b0f4e0dbc2478473073a0fb4a76965f1c57086c1a04407880e33c2713c65b2afe45e400f873f0739388e72883ec9c3f0e549788bd09c231a346f5437d87520df2706ce09008a3bba5edd2f717b52fce97b8bf298374bdc60d49c3a5ee270a335d2f70cd5118697b846093ab4bdc4ea4e03a5ee55b2058d2f7016126ae97b89aa836b4bdc0da4111a5ee04421a7d2f7069d2a4e97b8a92940f4bdc503487fa5ee21fa5bfd2f716fd0c0697b83009bf74bdc8f14deba5ee52723e8d2f70fa1377e97b933c92a34bdc4a8452ba5ee14aa374d2f70dd1376697b90569b774bdc84e4dada5ee3ba23c6d2f70f19366e97b90589b334bdcb154d5ba5ee4d726aad2f72a4522fe97b88be930b4bdc4c24d53a5ee479a6a6d2f72259155e97b85569a634bdc8d64ce3a5ee4a4a660d2f7225d32e697b947a90db4bdc4364635a5ee18d264dd2f729ed322697b9390976f4bdc5db4c61a5ee4dda62cd2f7244d312697b91a298874bdc85e4c35a5ee413260ad2f718692f4e97b8bd28a434bdc290485da5ee2172416d2f710592b5697b8ad4975f4bdc5d7449da5ee1272557d2f7155d25be97b896e93474bdc4d14a09a5ee28225a8d2f72b712ade97b9698912f4bdcb474877a5ee5a72379d2f70de5175697b85d4906f4bdc44b480da5ee43da360d2f7101917e697b90f483cf4bdc0f342fda5ee06b4aa081b317a504d697b80ad182a285411a9461048a139c17e85f9045a01cc09a81870d822ada09ad46109ce218c6218135054d1b0697b8c15142a02b412295b1106e20b4a3084df046a0bf42fc931d16a2115e1d8942885fb518427380ad048a20dcad882fd063a0c8c62196a510ee115c0eb81e30d81310e97b822d2d3a045c0764c15815a4eac50a82489077112441d4c11a8520fb2550c1f3154128f60528753947a1d4a5fbc6b522211c06085803707be2fdc782937f0e012fde1ef8f0528f23c6a4d4c1eb2a6513ce97b941b135213ca5c3c50118290c1697b809306092d6e2f985fb09ed1916103864493f7577c4fd4a9f8882110c2044a2ba63a44248d9489d953e0cb2440d269156628aa11fc23f1c99158e1f08bf6847f37ec2b18c89266a08fc7278dfb0f26353472585ad0a0e220472087310e5e1f9c86f9129224e511c72184d11c22158444e866d074620fc204479396b6482c8e546118a822fe22b1c8811c82158c1d28e43047e393c2d68b871bf652c48948d4d0fbe0f843cc8c491c89158e5c3823f1c9e22047208e4b0c2235341f08e450a823044204866d0f26158c0818e428bc710f42f14c1191024b147204611847e393c2d686111bf52e1e4408e41009a31844408e41009a3074724823f1c9e16b44408e41009a37ec2838e430a362e1c2978bad8c46434c2044b87847e393c2d68dfb0a0e1f6c3f38b872262388a5c3c8811c8201346fd8793047e393ca5894c31a992d863368924961b188c204489d9c9208fc727822f1c5a16b4b56483b888e10223c9c23f1c9e37ec082883b1c824eec3b887931c9a16b4205483b9076024c6448dfb0072041411f8e4f1c9a16b4a2b940f1c22390c1d1823f1c9e141c082942b22ca08bc716483b84ea08fc7278b611c9908fe6fd883b047e322444e8b871bf62c346a6803f1c9a0e941ef8e431c8a08c45918e10913b08fc644963311392e1e5c3823f191237ec048931710752e1e11f8c891bf60df441d423f847e3534586d2e7113b3904440d3051bf508fe6fd80bd00f6425444084091076144403d889d1c8a2d947218b0d280608fca224b0d961a00d405e85a50b6e16d43cb8c432366095c294822f16db2a5c98e489dad02210a440c10b1c9a20ec2888501006a02f403d90951102390ca678b650b4a210c7224881a5ee393405a8e11210a16944c2944511021a1c2908b84816b15440b794010a52201c05a84f725525642448d2f7060917e60b7860f13d22244a8882290bf217c4941483ba60a3902360d2f7217a08c411781e702364b2c44e8415106e55e405684e709be13b45a7969d01a20afc161883b0d822db436a8f9a96db1a2436d85fc967f566c4384ab980a6013c1f74a9d89762e1c76549f18c4a40624bbc977272a257a4bbcab9136525c65d68b108bcf0d6c39987ef0c4a112c33685e69293189420448258e661fbc4e0481b8a3a449a3b6c79109c24aea3adc97729211d6654e897113590c4618895d112911c9603692588e2313fc5ba41438246050a355c5cf257519ae2879051111a20b2334c45d26d5180e3679554805b00b4010814d1795)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7cb4f83c107a905de13a8b9f02e2153c0bb83ad046a01dc1ed826d0d650f6e13a8b9f0a9e0eb40b885b5269609cc2db83b302ee0f6c9128487065a0aac9e382fb1b310f6e5cf83ad269609cc1d992bb244a153c1969295130d0f0694692250982121ca7e832c85ff16d42b982750036153c69888b90d0a338c6ef826d07820bfc98e83db094a104e0ea920287b7153c13a83db002e007c1c0887f02e208d41d396bc878334c42a783c10ba646d41ff81df22065a2a1e0c2750036153c2b9868519c65a7c21541778a1e0f02012c275003605dc17480250bde15b4200c6810cd50096174827500360094828856f1756037a115d2a52265009691284bd02ee143c36c8633175e160c1f187bd10b24b9c13a801b05d2104c115855f0cd609b413987c3046212cc24494cb26d6534406c95210fa22d440f4864d08ea177c4318401166e461c98289f913362d0c0128b48897b09d436c81770a1e0ba400d8633175e160c1f187bd10b219ac136827324ce1f0c209852917a2006402795b50fa219f48cf84bd0c120a9a33ec1770a1e09d400d87bd04e61b643198baf25ce0ba42c184130462216413683e30cd61f0c25980d72a42013c01980190abe1224326851708ea177c30e84250622100459b9187241a4c14b298e58880359f44cd8a550cfa47f440a8a9915be100457047d183ae480a209c2e904ea006c36c81770c662ebc3358859046a271c41484128f87216413a801b0452546411a89c71052387ca1147bd82ee18cc31bc5cd10b918266a6832c82ef16d4304826d0db209d411791b902ee21aa304c60905d2448a304c27510ba1824305885901be18dc323823522661234a5f46378c6e2eaa3d9c167024a10cc961476d874647fa395c50f0d0e15c429084f68e5355f441693a88e0306240fd81bc8cf713fc1b6465580d2019c51d459f822a2e9a2a9c1b910c5148e1d1876c8a1305a40a240eb8a1203aa13dc4890db609ea20ec7c30969089e82194c71f2901ce03982270fa10c7e336843d17c10c5e57b8f32837f061c18f81be82bb49a413b413f8126584a09dc03108363d7a094c50723860852071c0e3027647c400d88b110e1038e25b80e3027618f409f883f23fe123c00b80190be60a8409d812923e2006c36a84c703aa075c0ec815d0f660c5c2b883df152a2a9c5d043178daa1a6c711869482bb118c22e89c3220614841e98e51130a0fb209fc3a30276038c14b91f723e20a8418b813f1032057218bd1f1025204ec2f980e304cb4a3c0ec954b0303006c13b889b2899038e09d812923ee1b548f880e30d061a340c08265251e13040eb92b70be60a6c18b82350d1a0fb42f986d509822f7434191f10036552c8c684f70aa636cc5f9431780360f840768235062e10469cd82c884bf097c13b4265827612dc0718265061e552c2fb87730cf638ac11a4317a31a453427b889b0ab90996094837e830304ec0c092b7096d060607184b7046a04ec0c0826504c6148c00b80b9228647fa0c0c6d502761a0c8c6868d025247c48fb8897232a30440aec37321fe0fb209fc13b0daa007495b84c081c7038c09d86d5257e1302071c13b025247c400d954b0daa09dc12f8225112e038c60a8694827704a48f8954b0daa131c0ec813b07be1a5c3479481064a45e409f948f167e593209fc13b07be52048fb91f101b6057436a84c703aa440c0ec8e270252130495a83ff1c0e025ca2a8c25185a311c08580a511f6307c2568ac88277057436a84c703aa07640eb8e270252130495a91f1003647dcaa5813f00a64b345e687912bca05441f68b3f1c6a2f7418b83a3027615c496882770b3e13dc2dd818108221e9c20e8406882327ac3948c7c830306043d38ff11fca101c5b28da6830310c43d38fe11b46101c5b28fec827f1b5426381d9025247c400d954b027e21bc3de83e510a21adc0718af72dad04fe8f886d507da15dc713812909824ad400e815d185a311c0858c2511e62f7424383a323e21b54aa591f7098e0754881884f030204fc47288c5181a23a209fc039095a282c09f84111cdd060649e8937181a234a0aec6d502ba15dc1ef87a10302130420f845d11a2121c8f886048b4738c45b28e32883b3fdc5b28fea83031b540ae8e2707be1e84260812900324364243841d098e07648a185bb0f1a1aec1d195a9025e0ab408e81d5283a4ad41f282ab0caa1b542bb801d098211d43d091f70b460b7c0c08c8d1902323c8738c8283031c040c08c6b18e6439c63a4181814a05040d0896112a625540c089628e03334c2258ccc8cab1b5426083a3098e07641ef91430aee04a495a801d0caa1c047008dff1bea439c2d18df28e030f9471387011ae2112c6bb47019c4e0f7c380844b1dfe2d9477b47019e3e1c0477e46559c4e04a436a84c1256a47dc1ef84c703aa07641f28577003a02ec8f88aef0746450c2438bdd2a961954395810b1416068447288c511d2303446f4a0b8406317496f86e71f111cae394844b1b9636346e985a321ce360a394c2031bde37448bf8d911bae140428d805f0a921ca232ac1290daa130495a91f707be131c0ea81d907ca15dc00e80bb23e22bbc1d191430812142c2bb86d50b46085439687350e5e43bc37e90df0caa042c6a893371aad195640f944f00be38520aec12923e2006c36a872b0d1e520432b8655178a) (ReplayFast.packedGroup 6 0xb7c32086a7071e0ab2353c295052207ec607464183f6060a253c115057e0144869889083330afc02890d30466224415f805102ca06640f1834b036e4b8426f8323244a131c3588722857f059491282bf00a24b848698165055e06cc27084a729864a3426386af0d5a1ac4937839d26a9129e08a81650196045c15f816f00a2434c15781ad2a82310c11a42bf82ca01440dc81b70332078c970883921a6138419182ab1aaa0a4415582bf0469059602880e101be045c8f98487251a131c8f886ad21a6129ca6f95a7272e3224a198164894f0454448961888df1ac4a26432f8d4e428c2258e72849b34ac1f98d1e83a730649bc4199993606dc6cd41219932068c69f410780864da2072c891046903261d18b2080575af401540bb8b02591c56795ae805712a401584c12ce21b549d48436805702ec11984a922960c3c05d801b2d7a09dc048808d04621304b3884c3294a1abc35686b10daa07a40eb81d90bae0324196826713e62364a228f9b0a2223047af846f01ca25dc5f3967d06de2214581894d020e0cbc01581990ed2257c93a81d2817724341d883b32d7a452c2548277017604840719620817712a4421914b04ee1cfc00d84a7049a130426194a525ce1abc35686d503aa07642c094452c8e0cb438480bb06e642a418695a92351129e2548843229609dc39f84b70b025114b238acf2752129c5fd90a8849b12a4421873f003610dc36d824d16a6190429085512151119e8d9846714551ae635c88cb1eba360c7ab8b651979232eb068f1b1ae22b7465746b99bce34f48458c3720f118ee2da85b702e20f7c288801b0c761ae4253463b845e16d42db81710ade144400d878b0c760cb414992032782129a3f4d2910d7a4a9a3c5c78d156e516231dc63b147a0c1c253463b846616d42db817107ca0f7c288863b1dbe3e0481f8db5119657a231dc8852ce25af431d8cb908ea5b74243878b16e5129e0b8802d240607640ea83df07ca16d4b5e96dd074615bc91285b70466144400d84f7094e1ad411789c6894f121c23a967119724a3425393b3231a1e341858267147a40b43f48885ad6223ac25888e68fd32dcc31d878b8862125a016c171251a59c41f283730a222b3ca2296412afa4ea421b8277045e060462781df03b200b49d946d788062de22b1c0510ac5181e9e786088bc7033405680a9137d175ea6590ff189d168e17d832c8ac343443a693a724b90bd60bd81d30eba0bd2190c5d712f6181c4dc4303a5861cd4006888484970c0c12540b5816a352c4fc8e2f25ce37e471d8e3d09f616b405a8d4b13f238bc19084df0a2610242d183e11c6638e42a0866d0ac21f9486f85e3082a38844f58231190d178e71d8e3d09f616b4a238e0e8b4727e471780b51a96014434c89f9141238ba190c0b51a9627e471792e113f238bc71d80b51a960f842f19428816b37e405a8c870f1638f43c98e3a816b02d471d41798e7e05e205ac10b00f627e471787e91c7a14446fc82350a020c84a078e310ed602d4710826d0b6a16dcb3492008643169405acdf90a0201ec11a89f91c5e1fa471e85110ed638840e08a152402511413b884306421b5c05a85a28fd31e4c6fc45e39c7238f42d684fb1c660f9c1f68b011c620e941d18e3714861fa43f287ef21be28ec50585e30811282e71e80e31416321a51dca3b190d290e64385410b5a13ec2b08a3b8cce19b42048a0b826a38844f58df88f1737e43c58df91c761404288804d2c66282c1c08df907ca352c618821494170e947188df91c761404396872f21de437c9b885a5108638cc118944b1c1d282671e8a09190e38ec2d68df90f26352c86b8e31046a03dc3088e32941301341d48e371c7638f42d68a692816506c5d68a6a93f34c146fc478ba60a38ba0dfc1f9037d0bfe2db82fe8eff4de41f9878b0efd27ae2a48af2938b0c9489c4721808200ec0238c6881ef0f8402880af00ee14a4105916701ba1c8445e811701ee09ac5a749b38216141c89d881f0e6a002c9ba49a7958a02924c3ca3d031e269c27b8243241125ae53a895d05ae290a49ed51904522a5a49bc1f503e2255a474d119074214944e248e5ab42285246fc1572a8922ee4b5895e8cfb08cc44841ab835619f2200c8bb0ada15cc2748401234d0ca61948b3491a7512489b48c584d22aca449c647136521d627e88748fff188c02187c1241a1ccc26987ef25d51fde2189450882f142c2e087c909261fdc3ff879d0e6e224c20b48bfad4a31248a68234913752fc1ea925900ce2be2428ce05089a3c52427c5070f8219b4a89482984ea006c919481982d20f3240ac73309aa4472406c0392bf51f5613a801b17ee0ce23e8c2ab06462822370c10b1b4d12be02184ae8d4f10c42198408895f1f0439a870f0e5a1e7437086a7095e4432089d4bf0092241ca71811310191f0e45e8ad480e701bc03944cd813e1a7497684cd26d91ef6056925e8f37118c6cc4727846a09b48a64723a9065132390c10f117d094613a801b111905763cd815c839f093c0e7889a80e301c412840a180e202820e6c07103991b7603890e28d6701c4390467d80e21c8a335c0710e4d074e03881d28bdf01c43ea45d38d121a0c3e644bd9e32112470544a5979e4f72215c6d10db90f6e1d4964287ab01a492c43c1a01a16b48054177ad7a153c0bb83a72b96)) (q (ReplayFast.packedGroup 6 0x53e0b081b9035a06cc0a7863f098d053e0f1848f029e47dc951858083c709d4012814f091d05860b080cb019e489494681e282c306e40b781ad0366013c0b0954103ce30d407e9225076d078e0d9804f071e530c0f1846f098d13be29c84ee92e31c5cb664927a4f6249c1b74951a68646049b8494d9566375249fc10b299d24369128a3c920709d400d86d9004a5aba44fc15f113d237e6728fc51eea3f2c3bf8fc287ab02f41ea44af886212ba414c47911bd20362ca88288f7b141c898458f89fa163a2abc205127d0d3e12b834e816f155c05b46cb802e1ef224ac4950d9513d6023880c8603077c18040238042008a270c4e109e923ae2468bf28e2715c45ed41cd895607320ddc7130375239e5bf81e691b30c3c51048b589da37ea2e2c03515b90efe2e283be911b01b45c6446183c61182180c1d506011d664818759080625e243ec281058921d619682fb055506d60da8c328c6f4ea4a5b85cb8b9618da430c8611cfe39642178e7090c359542248bd686b74ccc1ad472784ea006c416910a8d9b273476846b9912e02222b6d2f112711326246802a85ff05a405a42b584e60bfc26482b506f3121c41042b584da132441c823502ca09cc15a82ff04ca1a64b21837906a6123c00a84dd045a26445c58701278d132636f8273056a0bfc132940b0992075c2388820856b0994a05826d0ada4c7403b82730192169415a96b90dbe2c9cb4d8a2b11d216e426285db0d9a223425b83750dea4f1a2b6c235009a307217fd67114a1099617f82650b6e14442d282b50ada10042c1833b0a9a0e0400a804d0e4d15b617482ff84ca47742db851105fe15b42c1934b26be2ebc16f86b88adb144411782730b4a0ad42db85b50ada36b4410482bac1a35ea17fc26505fe16dc2da882b112e471c288838116b201349248681231a08d2415c2ff239a0aba17fc26523ba0bfc9af934b0a22169415a83d1153621741c0804d046a0b7c17486b98c36119e243802a85ff09942d282b523ba0f442888a9b05fe16dc2da856d0d1a338c1c092e1003200cc0268d5b08ce03240154467a80e16941958a670d710f4613a8511153621742db85b504e609b41e88ddf16d10f4611885270a222a6ca0283d1239a0ec41c08015045a22fc1608e1110f90f46288858305fe2a6c064931d08ce01dc1e883fd218a077c0ec81bd286520865208a6b14ca298c606895a84cb14441bc802b0b021444132848d06f10996288837904ca274400d851126ae1c344a3957706fa4a347698bf284cb2744288894710420992412c0ad2b6d1ef601380ad189d174e50d85d28e93045406f47218ce6001232ac0490f7a51dc32a825883cb13fc0f246f9880626ba28cc60b20bd0fdeaa1801b0a310e56390922d194a00d46b340ff81fe0fdc1ca839e8d9b144c2e882508d9757046b3803d1bf90bfe2a7858305fe15fa2acc0ad28ee2a4c9b3446d8c1e22d2228d51912e2557a125c5590495109e36686cb14950f5609e81a1146d04de0ec96a0800b001409b83a900550d7663187e484b305bc8c980ad035a06cc5e78031233a09642fc4189884e1142002c137074a0ea402682330462001486994a52c3100161ae83d5000a3b847e590431e82409c7d38507056625f2002c00503123b8c7618e8f1dae3abc27d8ae90566260a0c4c00503123cec3a48f2c8313001428e88ad1b821cbc31490df1f9a44a47e1400586de3cf4811903920763b747d2818922524fe415984d50fae00149d643d5a94a57921aec3712ce2038c5ac4189a04640e48fa903a826f08cc09b4187a502411209bc137258a0aba09bc04d258a1be40268699026e035444d4137809a1a6441283d5009a0254033813703f6079a09bd2c5009a43642708699104a025403594bf0206431c0b78187026e08cc9aa93c306ba123a09bc189009a4364270813708da01349628233176a40f45a094fb206520960b7818525451f0641287c08e9318a428d8dc08cf705ac961466b82d2111443a463b8c4a54ba129c66b0e92094a1a8d2692a9609da137c1c3234202920f2cae9247619ea016c86103ca20ac016922502e2014ca2a8b9f17a209bc13692650c7509be619826f06a22542465c1d703c6431c701486183ca05c41d1802a908757748b1482b83ca47340b841e584ea1604549809305460792391cee11d4a3b5c76c877f1945184661392df1f05136e02284da893f15dc528436f93de18446778ecb227a12a43088cef02063f8c1b785a5200a1404a2387d70fc243bc39b944b2276369424f8fee86df0dbc3088cef009a4364802802b200e16b425b94a514fa2a3c05284b120051c0e20195e88d4f437c3f390f90ac9184680286a7200e16b476587931b4a1c0c3088fee8e07127c4f746a780561a9c6d2810b1d9614043818f79038223ca381c76b1b491a9e03d86a725b627ba353d2e70765127e1b785630e0640140498cef07620ecc11a8ecb04d601dc98e86a7200e1e4c6d28117021e03dc7f789eb1ef202b424f8245143223a2353cecb01260ecc802810503823de497395e91b491a2e345882b2381190602396ce894f011402194d289474abc3e041bdaa8206f215fc86109450666065888b1a9904de09b955a82cb01440b282bf0332129c8f9864103c62f640eb816f05be121c43589d48c83129c0cc82bf02ca014486992e109c2) (q (ReplayFast.packedGroup 6 0xba4131884d091e0f4c4a744e182e23104aee944d03022e64a4b92d90bb627d4ab3848f09c21d1c2c684f5042a1cb439a872f21de1bf486f8757095a2d14490840316591d5e82393371a211d1e41d93052d263c6a179c2f302e21812179c74703f608bcb2f832305e51d1e17481710e8e123c52a952104ee49a422e8bd518824c1414f90168e8f1c7411988732bb91c7638e85110e8d1d2e015848d086d1d1e0b88a508e3b16044a394030daa47c494684c703b2060238dcce3091d1c660b891cd0aee00b238bc06d10fd1c06616810b188d0f5e1eb832c82c305841d846c9891211fa361c67729910c0e2838169060657e2359ca3d00091a7ea8c869f0596123c0eb87a28d3f183c247469b8076455a33cc1550d65194601191928c6b04f4380460d83e634349d845879326024c4bb82cf0b0e122e24585a5134a100c5bb82d715e9161e11880910126006c41195a1110652a435d86b1074e543c16544dfa92652fc00d809507b22b0c036871a891724cc46782d71221107626f84ed0a9e4e921cccf9b055d0d6e4c78832865f04942498bff083905c60728170841b4dac5c841b58a3a146c7ad40479e42161c1af90b7073206d4245804d1be200fc023908306ae146c11982311ee2019459187c7212650f4106801b24b252fc204803106b651a408e87030e5a3e642ad81c71185083613a826b15663e643818162808f0d7c6f88399036a122c02392b509ba137ca75832f24b20414a858f9904d60832197c35f065e42d2106c20d02210cbe023848b1802428c20481251be20cbc0d092c08b0f06d41cc8786836b06d4204804300d63dc40369083008e0e6428f90b706be1f1c90693e11f3906d60da848ba60a41c21cdc06700d2007c1cd41b580ce01a400f81b50737045457c41b5808e30cc0ca92b509be06d403590b71ee2015c6f8803f13fe2e1c04e824f276e3e62023cf21008e37c401f90b70466249c11895db1ee1011e0238233073204541188f711e420d7c85b90af202a249c3238ae9164a1f5c1f090ef2126512c0819082808f42dc85790711e42011c286836b0ee2437c1188f71282e0e6a1ccc3991e410e6e1199014873342dc1cc9071008e14349818399279641c21ccc233202a024c1d48103215e249c84190b706be4f943eb90ef21a208c47b88f9d17ca2fa42278b1d21450d7e283961685bb45a48ac41f78bc2246209fd38114790396138809313a247c413a84c9275204fc97383ad019a034c278964705ba07dc072888d04d6043c08b8c6483ef27448f8827509924ea409f82dd01aa0cb40699618827f47c413a964701260e6c09f89d123e209d426493a909e20b741b98271012647441cc832d03ee49b429b81bc827f024c4e8827123a247c413a84f10382122c288857d120a0d7c09f448b812647c413a964707370eb4049846703fe2a8a1ccd2a12c310ca6245864685cf070c4d342dd812622448f8850f04ea0b56150816f2c8e2b3c31a85fc84c705bc508413f812647441968aed05320a1c09f81ff114509561cc839b09d22f8a0b1ca5b02c659c4546416382c64a34525416382c62a0c4b28c0d14f907be4fd95aa82c7058c4b241a985aa4d420b1c163294a121c52d4163814a058c54781a9149607bc51482d114fa5674ac58a8d08ea11fa0f7c255151a058c54780a50352292c8ec87650fe21d8c3ab87690e3a29f45de81ee84ab058c54780a50352292cace8a7c8353058c54780a505ba4574187831d147205ec0d48a2904c61d7438e874b14f906a605282dd22ba0c7451c817b02c62a3c328830f03d60b9c546827b14fa09c42ef82a502821d2c92288fd035202d438c82b30d3e09a43a38255143d0b9e0b18a8f0652029216ec163151e029416e82e714522a34194d59514f9098e34d911882c7058c2fb8b5282c729f454680a5028211f40b18a2905aa19e438a876718a6552c52541638daa2a3430680a504c60ca45258587095a058c5444587ab7a308a131c65b2a7a54ec42a87cd031e098a0b1c163151a029436a860d0cb21f342c38a1b11fa0b7c4f182cb143e086c12a87470ec6552c52582d718a519e616a89a88c1b029430c860d14522a340aa82d52a96292c62987670e2a229c53e42f3a2f6008c60741ef814a2a3c2588a4b0d922d5c0f78a39065a19444db82f3109219e234dc27905020bcc51c463fa4d2596a1a6c34d04ed126e28d846f8a020d6a1a1c17b03550c8634d82a117150b368ec950d0935078e1d1837120be13da0e8c051104a465c186416182ca0eb20a7c01b0f85008ea52922508de06cc94684c70d62008c05480ad2899008e0278295037206cc0b081e3098e42fc35886af0d864a340a682a308de47dc247814f08ea05bc0d6813d059e550417e883700ae310c01182cd0c7e05941f0871712e209dc12788b703ce054c0e8954917260c843ad83430ece201445d956f134922ee4d689bb080623523adc95f131212ac45d41d18eb6260c4d781d10bc225e44bd897d1e3619cc79041d1962a2c3c55281d1159526be582891108062bd24c1c91b15fe2c624bdc979122625f44bd8b1b162a2c3cb2b8b0692fb40ac8188f451a120fcc55e497bac5a093440f81f108062afcaa94979a08a424484083f32c5918fe0f18161036606e40b781ad029a20dc17e934e88df04541dbc2a31121078e31f81b3098d) (ReplayFast.packedGroup 6 0x3762101d69b0e7e1d120cbc0e5086d04de2608137098505e654f8dfd088a3bca0a4c9850a1e1ca2031d2672d2d018628892b504ca0f7c1f2801d0c360e1485d868b00c2018c28582150e6a05240bc90bb0a16085439690f10746065c34e81a1199a4cbc1f8819bad3608d20cbcc9519064cbc2a483f1271a065c64841799a4a323c2258afc829309941f2838521760074345861b00c2018c28582150e5e437c39987ef07460f7c0bc969b032e30b425a814919da32ec4ee8d2e829300742e0819b02921c0405a419b99e24e3c69e4197874609520bcc55103820f7c2888c3d02f1018e13283df1a82102469581a1013e27fa030c68b04ca0f941c290bb0c360f7c0308d410812093469581a109990186345826507ca0e1485d861b07be01840318d250896323a031cc2d003a142c10a872d21e21d3404f80630896346c24c83f3265e0eec1dc8ccd0a76124440395a905d652ec66e4063813e007428582150e5a43c405a8c95191a0fcc1dd83b909aa12ac2cb8625192d018613283e5070a42ec345850b042a1cb4878861b07be103425a809f00c232546488c8d09264382030c09f06b2142c10a87350e1e1cb48788203003a065c57e8cf1177e346c69683f3024a44343e083bf07761b8c030819b0c3e18842a280630db912d66928c8f095e3482206c26507ca0e1485d868b0a16085439a861b07be10346928afd191d126687890d119e232f41f98be907720acc24895a919b9103604f801d081a346c64681a113fd103604f840d2176142c10a87330fde1cd4387872d21e212d46788bbf192a065c1f983bb077213542a28547093217a43b0861f0c4217ba25ac09f2176142c10a87330fde1cb487884b5016a0fcc1dd84d50e034e3c64b44b5a176142c10a87350f96068415595a9092212d2345c265070a186c1ef8ca918fe32d4657809f029232ac6588caf18fe112c1ef8ca9003a13f465086250e02329c28d868b26e614d2380cc5504691a2e28d83f318521fe21c2c61b04ca0f7c288801d0f220e8c3458ca11962329c6548cb5195e189427e851b013e0fcc29a87d721de43c41c283b9089e1244249942719551a2e28887910746186c13283df003a00fc3458ce919e633c4675851b013e0fcc10b872d21de43c41c283b9089e1244249942719d91a2e30d803f0a221e441d1826507be1a2c6a28d1f1a562c8c04f8cc30e024ce43c7470184ca0f7c69585110f220e8c1268d4100a64cbc1dd83b919a614ec24884932802201c6998027231e21ec0a8468b807e142c10a872d0e6643c43f7868b1a3a346c68c8625013e483426884d3077a4e3c25585e48d1700fc28582150e5a43c4877863b1a4e34f404f83f307760ee4268849109260e14697844f284d186e13283df07ca144400e8c7d18d231b463a850b0c361e4463c83a30c4a31cc1f990dd0c75186e13283e518fa31a400e8c6d217631dc633844b18f2142c9584613855e0aac18e92e28c0f09ac98e407384b2195403982348b37156c2cd45d183ba077c4c6458d89da17342e894b2805300a405680ab0152181a2c2c6592499037602880dc89c317dc5d5814b2296075444e44a78d1602d224fc4a71bf90e2ea42861282e3050405a40bf853a3352016d4d5039d0076174838b017e08cc00e802d02e208bc2da85b70b4a123c708829f1732127c27a82150e5e437c52a9497188258349b8845d1e8e3d5c2238f5a893f295496996d50b190e2eb5e801c817f0e2c00e802d02e2127c05f446ba8aa499205fc01d04e600b40b89521017e09d4966802d04660e540b8822f003a1694270846b18550d861f180de817f02fc00e802d02e209cca9040bf805a05c41b0402d8eb61d742a8822f0a22161400e8275003616d42db8747280a186c136824724c21e2c3f49265012e44143ab823307162e240168b9f04e616940158475074602fc3808884817f02fc69e8de721162d9483c40bfa17602fc6578f1b1ae2171474c40bfac1a140465e8f3f1b06386c08580be8ebb13242c2475b8e8e1d5c119801d04ea0e2c5c48585005a42ec30d822f04e6169417482df055a316c3ad84e1188e2d723adc0a511de042c8d04757803a16d42db82e91bd51c6638c88fe8c371d1c30d4719918e303447c461b8b0a0e2c288801d04e60ba416f8719280a2a6c9af934b10ba4ecc30d81d52aa11c661c5801d04e60b7c1749439173e1c64150858504ea2e24288826d045e16d42db8233003615bc3f4919f11de1e3401584752dba1c0638084968e8f007438ec57704c91c662c287190039161600e838b0a2208bc2db827323ba43643c885770ade005c5e496bd098e11d40ea81d72a420d84a1c93b3269a0ba44004361847e05664ed80a481d328fc529815914be23cc52c80e906c113866b2882b1b6d0e2e912801c85e703b448342d58716234212ac45d04a9098e3118584803b00748f8823304c6224200ec71d05aa038caa5801d0d1a4a3c0ea81d9052e46245fa85f30a1e060216ac01d04c7143c16a401d8e3a0074071928d0a2255f4a2283e504c61384179874b0e3a0074071928d159e1444a2296412766077c0c044e1803a144438e928d01c65114aee860485e72ad4a2642638a2200b43c8401d85ca1c7417991f70af208cc25b928f03b200740b8826309c257740b8897284c74a3c0ec84b723ee1b54a2a829f10c6)))) (q (q (ReplayFast.packedGroup 6 0x4be0d7801b0a2200740978577070207a602683d1046906be0d781e18a22007407186d503c200acabb89470afe4d5c1d491cd0a9a23ac0308a850469078607191dc835f06bc2bd928d04ee1cfc30241af803616041b983e5035e00ac264928d03f60ea41d193a9086e04aca508ab518422f2a095c299025506be2c08511288a591c56796412afa0dcc015846709924a349d48437065a04ac140828705f20ce425f827701f2313c3a7886c833721e48d9412b80c2066c00e82a903c20994095856f244a51545e4819b03c20074154802b04ca04ac288801b00c2014c91293af0ade480c0eb92d12d6a30cca6881d501c64a34196819309924b9c186864d003a157c47787a7068a101c08583370dc104ae03096b501c64a3423392e700a6144400e957d288a06bc0a8812b07ad06be02991d703f605340d786af13a609dc07c8c4f044625ba0f0d3d500c1066e03080e527a904be2bb91dc80c300741558061018213241c940e985a24a22060c01d2c710186060868d061e018413a92db0bbe144400e85b50b6e2e7c0cd92b723fe0064708882d0c9a078417183f9244a09cc901812f09120cb40f481d717424c9c00e855f04f60e5c07489e484f72cf44fe899b16922d0c05a840f1cad078600e82348337030434680610b6e16d444b8275003600741a9856f20a252da030c0610036144406094750d1a2614b23957d275220b4270412f857e0644972848926d5030600e82a680c34b6c288801d06fe47748e882a704e2039413a868d146a522c1eb403d855228d415340079d7a0df401e800701c63ac2003c03d000e47dc431801d2c7200f2003c01d007a3aec3338ead1ac2018434680070c4a111c418886880c3358401e8ebb1d5e06948fb80a4807b030401e8061025e4f54758800709fa007475686251d76111c1b38b3b02c61dc429c90df13ba3a2ca09928d04f6247c8e9815c825f00f40cd40c180c2591c56784f1007a00740978eb105560df475d83df0a22001c06084311d6e119c8c540c19d6a3aec00e8ead000e189403080c11d6e128424984c9172904be0978eba83370074155412f807a001c223801d1d5a13f40308acf025e3584020836b0ee2437c4ee8e8b01ca13249468db312ed04be00384fd003a3ab43128ebb088e07843ba87ef055604bc3fb8eb6825f0df41f1801d1d5a001c31280610183039400e918b05aa0ca45bb403d86fa018400e8ead0a1e00f46b083e507c651147588eb51d763a842788acf2c8e03040978beb265e4bbc75b83f107e6124475992ab12da37dc3518eb9089218a40b587b4825f13fc75d8eb50f1243c43be876f06d641540f080330d463acc217812f1d6d0306030803d1ac20df41f28eb12c8e13fc28794451d420f8c75a801d0182066c878876f06d6154c351419ba65e0fc41f9819b1d650306030850f007a35841be83e51d6215f4b2094451d423aec1f18eb5003a3abc87d8a1301aa475415392ab11363adc64f8beb222a52ba01ec0c1007a37dc05e837d00c20fa451a84c9275103062878061018100f62878061007a03062a7857c807b00f40608c9f065e02f41f4837c865f143c98a40c180c20074756810b02ce021c37f8779295e0304758403d86fa00747568eb3007a327c9a18b650dfe3ad43bc83df295e3ac201eceb30a360d5c01e850f00c20cbc95b8eb10e2248f43b7861d25ca51141188eb71d423a2c0928ad0865f00f4287837d1d7211a41ef850b1d763ad421f832f1d6e4b9426492c488d300747568eb91d62110c0f28620833752f40cd437d84ca3ac427f8061003a3ab4528858106fa358438887750ee21fbc86f91f7014a11a43468ebb034a3aba234c667000e189424c437d80c2039457140619d7601842d2801d1d5a0994758837d08d2327c00389f1295d11a6287806104ea006c2d2801d1d5a13fc2da85b7112e0df464f8235007652bc846876f0ee2145c28d90f121be1c345c286b91d665ab442e8ea11d6a3ae45f8921c86fb16941be82311d723a2c21d8b7c86fb01841be8ebb1d6209d42d282311d162df428e8b33088e10bc84386a3000e3adc6b0838f113611a490c4061803a3ab430f8d610caa0f7c75d8eb50c36327c03096bc8cab187c6b085b70b6a00747568eb109fe1c443b890df0b4a132c29986250a2e001c44b88588c3f16dc2da85770b4a00741f2802507c63ac475a8ebb0c3e07843b790f10caa327c11a803b28be4234750851717d6216455b8eb68cab0f9475885770b6a16dc0128ebb0c3e16945be862184623a2a30fc4471bd6001a30dc10b013e16945b28eb30c3637dc029861f0df61f6c04384cb02da189475c876d000d187e08585a508171e54205461b821600d40d08167230651c2285c3e51ac2068475d40c18a2251142c08ea107ca358475d810b23060302166c8e1121e2494166892086bf142c1af45e59df23aa48738e9a80c34adc03042b98bb20ae22e5d5c9153e2d9a2cbcefd28963c120bcc17910a23baa2a3d5190842495c8c2454592b605040524535887e10f420444278d9e109c52644cd890e2c9a25ac0f9117a079a24cc53509a617921c9c5110bfa172c9d4412f825e0e4c8c24127824e304a206c1150ca90efe035807707610ee62a18c16870b05a40a142c985924b441709217275504d69d58d5302690956a808767100a2112126c5392d46) (ReplayFast.packedGroup 6 0x4b5a0b8c171044609d4186922505e600941f7430d94a205c6186817104e60094a05836306b620820b8c171061b088c13a801b004a0234b5e830d0d860fba186d225004a09d4a6583ee82e30be411182730dbe0094048940b0b720d8c2c9837914c6256c26293df014a1bd40b842cba4724dac253422384460ea4b5e4223856a038c9128273004a09d4a7c810300d601a4a0582cb0446260450082d588e20b5217cc6df05cf00947fc42d596820dba050c44d01410b36012827528d617b4b2542c18036487c8ea80ec857f10348c98023046901ce0d98072850f008c4314253888a0c0a111c6d90c91077e12b931a838b00942c0418d804a15f20bbc02528d9056e19a825282570884b224063825612dc03185710d1a05bc3408687004a00748f8965b17da123c67184c7039e075c2e78a94825747dc340868d02de018c072802506a204ac2b883ad012202340bb8687003a056c274918d2c720234048816f038a16140c69103027256820e2c08d012205bc0e280272b420a4456685dc804f009c26c41c5ab1a59120bbd3af28aa218c7af894e82b71a340b78b5a816f00940d74063896e1a040129577105a29442338061a51a2082012c02502b61324139846710410096b5e827314a2018413a8025297e489492f4025816e0f8c012856f0aee15d413a801b003a08d413684150b6e475c90180ed2a42075c03188df11ba0a1c8a64063803623744c04061a44a018452885770aea077c36f827304da018c11180b72a4209d400d85a5003a16d442e81c50a561974196823104520afc0bb810b11e505de0bb8db0857f4d84672422380c229441f483b5016e5a7c2bb82732a42077c13a894f059a52fc111810b10ba541c143c287054a0ca2111c57729dd077e528856f0aea09d400d86bd1172123a030ca510aea1e442da85b703be175403041df8b6a09cc2db8a510aea1e442bb8b9f03264b6c05b85a510b2145c8eb81df0d6a466c11480610dd2168ca90823f05aa11bc39141df8b6e29442da85750ade09d400d801d0e4e1c6a0bbd4212bde36dc6378bef1b5d03ee9e68211115a00fc6e140b7816e05dc0ad82e726be5af400e83a701f608d20bbc0b7003a5a6c11a80b7297a5af4173935f0a4a01b413a8a61003a09cc42e8177050e0aba0bbc0b7297a5af4173806d20d6502207fc52901f701dc42b40b7816e08c4b5e80b704ea01b41d3859505ce007413985b701f619342a68177068a0e7c70f80ff0b0613a459891c903be088c2ef96bd032609d40368a61092a0e9c1cf8517003a0b9c2d2855f091e1a7c30e8237057e0b044308337230d0b061888a1d148a0e5cac942bf84ea5af40368a61065d088e891848e83bf524c212417782ee185400e95190b6e5af42ca80b701f609cc13a806d14c20e9c173854d0d6a006c00e930d003a37ac5c787d110e905deb5e80b704ea0e9ca4940fb874e1f342318716816f007411a80b723a60afc2ba8a50816f16dc00e96bd074608d4139815b04ea09b498e80fb23ae037c1ca827500360e340ad870d0a1e13e400e85952d7a1ad4279910505ce0e8c2d2822302ee02dc09f81df0552588c5af842917aa4fdc265427b821618ba0efc01d122d03ee00e96bd046a09b498e8595220a09cc17392290f9a22fc160827b0a1e0be413a801b0f2e077c07d830d05520aacaa0832c85f30b9c0ad934b02ee0be213dd6bd02b60b9c2c1854f071a48a413d42e7803a0b9c2ca8353046a266419c435385ce16542b996bd04ea006c00e806d074e3184200948f1356123a173d6bd0aee03243698275003600741a9823500da0e9c9ce840114c22edc62c94a3284609cc340845d05ce31044bb4353ad7a15cc90e948f10b90d1600e84dd0ad90ce6136931c866f14049a2432f803a02d40ad815886531ab435b889710b2056c00e823504524d84171c15901690a1e35b86ad0d6a0c3c0ad85770aea09d400d801d23ae0cb443a92a70cbe13bc143821b04520d02143c15b04ea007411a87252335056e00e815b050e14a41714287a44a15dc095815b09d20eb41188519050e0be42ba8091003a2d6414e961885f30074a5b82a8850f056c274812b075a08c48cd86b50122023413985b50aee09d400d940d244a0cb4143939911024aca143c57704e64894196812b075a02340488275003650342b7815b09d208c48cd86b5050e0a64a2a8bc906190a1e2bb812b075609d42ba856f04da09cc0ad84e9075a023404882310a3216d4948919b0d6a006c30b92250c6e503423a801d2a5a00c43d38997050e0f2424b428788ea194c24b415b84e609b42db85b50ade15dc2ba82750036007427b85d5112e0aac154815b046a0234048940d244a0cb4954846b0619056e095801d0b6e16d42b7857504ea006c27b88970baa0aa4139826d0aee08c44d883ad050e12cc44682bf0742185c45592a702b60cb422c880c85c708d41d3802a85ab36dc8178d0516ca409a15fc529003a16d42db826d16d90a1e00e82350a5201dc1f1827b90ae088e90181d90f2d04ae07281af244a03940d7871d025507a6264863682570394264801d025609941b986372c3104be20586fa825706bc097801d03d200ac1d48273046a16dc2da85110702007411184ef244a480c09584671f3621d419681d5278e46343ea422385360a9403041e9835e006c00e837303d1)) (q (ReplayFast.packedGroup 6 0x58a182c0b50a8a298a0a9c10f2bae054a171ca1515650b7608585988577095c30441e5888601140f242b388924492039c073194509960df8162830f0acc0328e6480e701cc637803f05ba540c17181871a0e027c28082bb260e09b45598cfc80e70b74a8182e3030e01cc182809f1a0e16b4280960f104a095c2b18651180a065467e823f1a0615044278d090a264b948278cfe80e73394182809f05ba540c1718d070b5a08d450a8c4b19fa150458b8c6f00a2209468189d900e60992182c275030f027c16e950305c6061c68342e3838202da170d1570c621de216ed503198e027c16e8d07016e04141a895e918dd0b7604f8cc70a860b262d6930a858700e43ec42bb8a024cd489d8c6e850716b439887390e5d099604f823f008657e439790df0e6a1eec2f392fb1a1233e4028809f047e0b3c8948cfb0eda340416e843f0c521212130c62927c9095e0fb8ba8848b009418b41f7804a09d400d8b3f11621e0a0eec5e10c0211dc9eb41d38a0213ec77141bf837e074c0e48a5d12b24894052959d14a9074e52f80250f06169445088b12b3629420dfc273147d05d676793051fb505be012940a827f05c411a4119811608d208ac5ad19e503d6199867881e703d430382df01ea022c08a811901162b5c07a86072ac2474495080f3035e0e8c2898c0b0bf9046604580f52b060456af0969a81eb08bc08a808b23a22b5c0b781ff29ba03d462180f1023223740ba813f01ca560c07981bf05920aa20dfc16f050600c402991f116b105d64738281134504fe045915d15ae47449508275020a05d441e915d05c21b6c97e860f0676190c09f829d013e192c0c3c5ad02c5046604581ff045e45748e88c4301ea537408a92a1020a08b413084e90a4e04640ba915d26c105d60ba94b88233022c8ae80f523a24a841b184b30762121c41091f106e658ea08ac22f030e137408c850f0382022c8e892a1020a07fc8ae80f510ee286c8f88115027e20f4a5c4119837e137404591d103fe03d443b83ef023106fe04591d12542144c0d785130cf9061e04591d12542212c2898305030d06be74182ae830f0eb41ba837121a658620c2c487076505f66d585ad1b51054e02785f91836054208dc00b184d046652880f3811607fc08d80f322922b5caf183ad0766215c26e84e70a52591208ad1230bfd04464ce85ad1775022e119808a817716b45994093a58a0faa045d41313ce024c045811507dd024e08a91f104ea022c2788093017609c441e8a5d14be07dc52a408b80f609c4088811501150446049883d147e04f40498275169604440b989588223024cab5408b812620f404580b504ea04640ca8a5b10b628fc52e8427030a0dfc27c8513012625640f983470ece1d440be8a5704620444a8c8153144647ac15d847d292a12ea08cc093107a0b8a045c08b02320c3c0b7804d01261f14a9095ef1152196c18592c5038d045e158931c8197218c54980cb05fa0582070c6570cc60cb206dc20b021e066408b829b01b6077416188af0ba6038444e40db99821042064c0c901b63b8c00e80251d8606bc0728271176220f206dc0c9013e16b4b5e81628193001465180c91aca05941f283e11dc6061c1d180db013d061e0648d6502ca3b7c0c3823f107e3b9422583e51dc619b44378b3c830f03246b281651dbe0f9477183e100a20014651809f01b6148c1d1876d1db63b94437843114d9036e2d68ed91dae43040e940c9817a032477180250a2206bc0c380e50f210326064823f07aa3b7a064c09f000a328c3758e8f0abe02f483480c91dbe0fb406d8ed70a520e8c5e194dd037d036e05e809f000a328c2d684fb20d2036a0dfc09f0b5a157c4918a350d222d8477240c98192001413280bd194641a404f8ed7006a3b8c27d9382830f3b7c11f83d51ac9036e01a94ce813f027c0028338813f027c1a980db208606bc19c40db9a0a0d6c0df82351a0a3d0402e83391dc2141c01c809f042a1cd437e818707c2036c0b280232072242c11f41879dc2141c0df8d050072085439887e71e820ce48179135220222548138245074620fc0c342459dc2141c0df8d050072085439887e7205e44d439a86fd0e5a43c47a0805d013e40e4a27890b080608fc99782bf1f0506fe19c8d0506b601441a9809f066e02b4117825721fe0cd413b81bf04890cde77085071a0a00e410a87310fce1cd437e872d06b60ce47c190f11a0a08bc7e5837d205e029c9979135141e100c19b9027010e0e8c0b6903886fb027c2b1435b9dc226cc6db4353804a410c682826d06a615042a1902f15663e0a1a9c02520863b842d28bf8868b05a411f409f8672027c6db834506a3039496d43459dc2027c6db9043022e043c1a2823f0bf2141c19c80051a0a027c6db8051020a05bc40f80570dda00c21a2cee10a0e0ce40028d05007257e439a86fd067200146828105010e513c0b38f41045e3f2a04fc339000a3414770809f1366410a19cd01b260a3b8219bc3f107e65a6c813409f800a3b84682802504ca0f7c817809f035e042c0e08610866b0cdc82181c106690cde770840d066e105429d8d05007204a4333903f0cda04d48224337881a08d219ad45f057d09660278258865f00943c1432989225aaa0e4c6d904ea006c01281c90b710c3612386c106590bce0128af684470c3c51e952b2a22) (q (ReplayFast.packedGroup 6 0x13b6619841089cf2ac4b638de489c323244ba90b30c4e42920a4c02502910b4e012857d2afa4fb2064c0c91da909561698254895f0e9c934449f8b9a198c08c447182ca3114ad483e1233d0d2e4a480b48377402c80980b51ffa12bc76741b1a14a111485940dd8c8213d424f402f854203740b284e709c200bc16a838104660d2c06f8023036e121c0b095c30362461427484ed08e20c8c0dd40dd89ce08cc1d984e1005e08bc06f80dd0d9613be35884c489cf138401784e702021092273c4e101be06dc26386b109861e8c1a58d4d1392057420044e1a44a037a073c04301a5000600080e683a300040e844df8002194205bc001016d0966000825886c300044df412b80020d82013c001004d006e00d812a8583000416042bf80020afa25ac01b0969137600d85d081bb000406e44d98002137a20ec01b0839132e0008a60897f000438c44b380021d2a245c001091512a600094f8894300043ac449980362d6a1a6c001069900be000802e892f000431f414f8002053a0f1c01b03c5114600d8450892b0004b25449180365b62242c001104911f6000856288e700044d244718002210a237c0010bad11ae000889a82270004089446980024e22231c01b130d097e000825e830300040c0445980361caa1cec0010739111e00d889c83df006c0f7431180020c42221c01b2a810bf600d82fc886f006c38944298036270a212c001123910660008db2882b00045d1441180024962207c0012b6d102e000874282070004081440780021d3a0edc01b03b51006000860487f30004a2643e58002247a1c7c001071d0f7e00d888287b3006cb1443d7803623721e8c00116ed0ede0008b96873f006c9194397800224a21cac00129950e4e00d95de87230004b44438d80364f3a1c0c00110d503b600080ec86fb006c6714377803650321bac01b0e110d6e00d922086a7006c5e543518002465a1a3c01b10a50cee00094c286730004413433780022b5219ac01b1181080600d82008667006c33b40898036022218bc01b11790b56000939e84ef0004b2f4275803622c2138c01b07b109ae00d88a4845b0004a714229800252fa106c0012481082e000919283ff000487f41fd8036222a06cc00101b1037e00080de8383000413b409580020252018c01b006106f600088f68333000448041538002231a0a5c00111e104ee00088fe8233006c27b4111800223b2087c00111ad041600088f281ef000449a40f3800224b2078c00111f5039600088f881b7000448440d580022502068c0011255033600088f48197000449d408b8002246a00dc01b00030344000808b019a12a406a848701950356a09833881a74e1c61f40d1a3e209c406580d10002034c8d286ad03fe1e8c254801d011604141358891052e4eaca598a3d00e6027c0e980d50cfe03241d1944f2a3a3cea06ac08b00e60414982882e81a308bc00040cb84ea058c00082cf14a203448f880cb13fa09c457386030ece201404584a928262d3444884750bbe211416f8aac81a70004150867d00010346000808b019b0354a9483b71569032e06680cb014903360ff8475029655aa065c00104e20b3c4ac94f5147d01bea4185551555003e7f985ad1fe9000608c826b00de0004065800f01ee014442f810f00ee07fcb4d87450d7e22cc8af40cb8002022cac18b0b1271003e08c806f03fe09ac0878001001e5a6c3a286bf1aaa03c4588400fa3e204644d8848703fe09ac000931d00de054c1058077001e032c9cb820d066e09c49e393ab01a2034c14d80cc81a70a9c330832c81a307fc88f84c70d62457a066c08b054e0a0451e823f00e6298c4ad81670221032e037810f02320004294807704e207fc135820b23e214dc0698b11169e3554a0682a6801f043c0688199140500060658265019609c4a09806f021e00044e891f1019a2a4c31b81fc8003022c082883d062e03cc2d6800f001600040068cf30dce3f9a065c06f021e0464a098271011607fc135820b01ca05841d680cb23e214dc06981fd07c20dc45ac940901b608b402b83330f4e03ce0458105062e16b44e6960319e503c60698a5080df09c4045826b02325784a6e8ad701e247c4a09806f25161abc19d847107622d0441e836e80df06f4045811905aa03ccaf094dd00de0cdc1d6837301ca504c13880f104160f643d3813a837b1abc8d2413b862e022c13a8163139a16b46d489b319e503cea09811901165374037826b01e61abc35a848f0c324532079c1190116537403791f101e2474413881ff04d6082c13a91a50d5a04ecb23822d037a070404591d1286603ca09dd413091e022c08c91a505aa0fb41f786ad2bc25374037833708ea504c8f880f123a22b5c13881ff04d6082c2398335078e04ec20c8377157213dc55a822910010cd64c883dd09ce21da16ac2d52b06294216ac08b0232537407895e104e209ac19a8c0b25161abc16a833b076220f219dc20b23665a6c98e8a2b08a226c41ba805325ca0c16a5293c685ab0cd494586af01160464a6e80f12bc209ac10582d523665a6c98e84511362014ca52830485ab022c56b83b105a90ce61388820866f46ccb4d839110ad0cd6138837914a10cce13a816283fb034c8f88119041607fc15582af1aaa00c462181fd28310c5e0458105202233d4768951d1fd1044607282750222) (ReplayFast.packedGroup 6 0x23c049960d1dfa329c2e28d6881273d547ac8e93113235fa047d3710fae1f848778737258e3e7410a8c9c80db218c067844280d70104a39400f800605c400180091fb6003c762892f00d6015c0368fd1011e1cb487787cf07e21002047d13b28d2367423580b480d700247ed8003001e09942d68fdd0b6208c47978ec5125e1e1c04a84111b3a00cc05a89cb22761cb439a90ef21e21c14047847512b2100408283f103e250f40358b2b14ae1174a8c8fd51446295421c81a8811f36742d68fdd06de1ffc7ef84b70a1e15347bb8703011e153c0bb8fd928a63f02047d32f1fa5003e007802b09920e9c27b8197046202447e88f2f00d62cc47e990e7178e3dda035cfd100ca0094762892f1fb6367401f806b1eee542ca21816308064c82035cfd1042e1cb487790d1289650444208fd2801f3f6c7ee8ec5125e16b400780b528d21cc4353872e801f1e4c6ce85ad081a3ddc3de85430fca47d486f8fd1288e132c4d88f2e8013000c035808f0012003c23e80bf009a47fc04940bf801e0dbc1d280ef1d9e3b1c05f912881df03bc6d48d9f0b5a082c89440efa3961e4c3968fe704de43bc2d282311e6a50f47ce83f108f611dc239409386de12ec27384e123961e4c39990130fde10f408a831f0bd602d47cf82990009003e026800f01de434c00780ef0326024c1d281bb1d923fcc3c98da0837706ec44c8ecf11a63b1a077c36f0976139c44c88da801f05c48a594a5098613040ec86b1046201340ff84f08013000c035800901de05c40c9800f02c503be001806b08fa03bc104826f2ca21e4c105c7db0fce1ef46c480b90ab6082a137cda9162e14ec2a1826f1ef503be104836f03260f042d682311e6a36a48e5872d21de1cd438290d10b52141c0818fe71f3a5044a1e845301de100c4e78c1f2a12026c0ce815a841300247648ecf2ca202fe3eb90d103261b3413283a51d8e02fc2a18ea30a760822137c0b904172f240b1420981720924625824f28223a3205fd1f51d9d00260c9854100121b3476784fb017e0ed497c8ec70a3616cc29787890fae0eec877800b0f9d06ee6d48b011b3d064615a8b6b0313545407940bf874a0992004c36f017e22646d480092026191c0c494a50e910626805866d087a038c5cd400986de02fc44c8da90a0e0024880900b031202d421f847f14fd06262a987212015002628387e30fda43c439b9469042a02d400494a707e63f9a05fc5ad06ba44da047c0bf03220ea402681891d9e1a641f08da92016045405a8411011e30ca08ac66d0229064695b9013031316b41d48264826b16b413240bf826a064c41c83ed017e4adc1188471055504d605f92b7037616b40b8816280d7000c0c981351fea06240c8806b082906460c981031fd2064c8088ed110720f846d5803f03221874a97419183263cdc1d490111da2140441c848f07c2113c6d58f9d007e1f1a0c4c00303263b440c481030006064c1188f371fd2000c02691ff04110626001808d0462000c0c983a51fd240441b781351fea3b4479b8209031202d4021819107e250f499c878483233b4405a80430a26404428090b9201a36ac0d08191209e3ffa0c8c513217236ac7f48f3700ca0d5c2e78191286e108c7be811d0c8906260c98f37238e0a748068fa103123ffc95583c906690826001819320220dbc280804d008e249c3ff93e5016a1f5c8778be51ffe52949d74135800608c408181931e6e40441da8ed11fd2512c3c28737042e064c021803f016a36ac206888e817f0ea4026841107b60e6cb3340038ae6339c05b8cf519e63284001813500a20822001c003017e32842b98ce7016e33d4679855904131e4c6364135800602fc650857319ce02dc67a8cf30b5a082433395b319ee082c58b8c6d0672121409a8c0f2905082e2b98ce7016e02fc67a854105c633aa104cca10ae6339c05b8cf519e616b4b614115889613fa05fc57319ce02dc6508cf5198a150c1648cf2800702fc67b857319ce02dc67a811519d6150467880730ce632840839153016a105c98987e319da000c8788329129502fe2b98ce7016e33d408a8ceb19e201cc05f80b5020e328205fc57319ce02dc08a820919ea33cc2d684fb19d633c40398673041633142b480be8417082c0b181b3240508261f691c704dd04560398cf10ae6339c05b8cf50aea02d408a83e118da33cc27d85ad1c8e1fb439b913b19410456678857319ce02dc67a82b5238e33dc34b8115041115d609e857319ce11f41374573a60a32820e6c6cf17f9072e3628601105207340e586750f52169c315428d8b420404110926b0e7e09dc05c828d11c915be17485f70da2448c34944db88160d82050c4db014115b656080d4867f0cfc41e4563804a0fb2213c5a5084d157e16b860c892f009424b4197804a065a190c01d064115560128b828a9b0094a22454b804a500a2a2c0252aed001e0038ebe8a6f00942dc4047808e351a265c06d099511860eb84608a2300949ab437f804a26120c9c511032600ac1bf42f586620bd2295c79b0f99118e18784628a4f15649ac44178862105a292c01d1279073636281cc8a33017c9a3450b8a9622d2228c61908a113fe28391cb102a473a1fac3f507bd116601289850af217cc22c806289fb48e48c5843489ef143c031814889eb00944a344f3804a2b3a278c2670381))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5a047cf53074606d200fc1bf091a08cc0df82f901021b7c29b8593003e023c1d68857017f4894076401f85e6020436f85370b220c3c136801f052e52cc486408f8dbe059404a922506e2118a00fc6df0a6e164418782f304da0444123801f052a52ca00fc26d0dbe14dc2c88081037e08cc00f8111048e2acc16f83a3017e0c3c117816f055a0c040478c51051248bca958b5d03c630345204111861e0204179890d08260c2a00fc6df0a6e164c18782f9004a0eb428a885704a2007cad883071219023e01890bb011d02fe1878081004a09b401884f9122618f42fe858d1219029e22783a308ba2b1c79392b91e91028674f8e9d1d1e3a2c749829f074637cc0508e90812700dc01c80351aba37cc2a98e8e8053072404086df014e475c0df809306e214dc014859105e609b40528111240607540eb80bf07ae1e9c00141119566158a05fd3b306161d4c03940a781025aec0df86df06f21312014c6df0052037c0b284c480531b7c04a80a90b260dc48eb825108c6480c03981d705760a240144095a3ae103a049c1bf004a0ecc1d681c90dbe121c266809323ae03b2049c3ef104102061978275048900c60188171037e0be4018823501020ecc24389e0810302540df827303ee489404080311d9e05bc17983630446027c19686df0a6e32c411a826d05f20dc412882890336074477c8d7300be2d947808081012a5a041f08ea90fa635ca040c111004a029c0498ded010202fc7ca810b25bd04460188170810300c40b88025014e024c6f68081076a00c411a826d1a86064c0b0813305e604445b291d505f241fc0cd83a32b5228aa0b0c0950da60b9c0c980a7004a350c018826d046a024c6f6808102de0bcc438811116ca1b048c695b12b320dc483f8119003e0a3c0cd41338326029c0128d43006209cc1368235012637b4040809502de2d9483f8529263a044417c837306e20e8c0cd91b314561144ab2846304860c3404f4111806208d41368025014e350c0498ded01022d9483f931d076a5a6c10182811551024e13992250222095c196809302660a6c9128081076a025401282f303a20f9a099c0a7004a3a1412b92250062240c80890b7278e42c4225897681270bcc0494111a44a095c0188025014e020404f827302223e5451e890305d60c1c8b690eb0e5a084c27c85fd06bd044601280a7244a121406640a782c20202041c541261502062d28083013e044404080a70266375458b831504da5b0c29d8f8d048e0924337818f21220a74179830882675a04041809f0222169498596c30a8619cc7c940a78106027c088850704261cc43f381ba8103020c04f81110a0e16940538e670426010c98587350e6248fc29d87050fce3e340dd809f1baa02043db41118106027c012908f004a02540888ded07c20332088c0252d023e5404e89ff034a42c2041c095004a020c84796811f2a04441f08ded25be00c4012810b02e2350a088c02501060336982906c8107169404180a702220b3406687bd0a861fb458b8737279a370a066d681019904460539681012a16941f081110a863e4c6c7803f0ef60a947cb40a7ad02141c04a85a5014e0f840998543261504ce0188f931c4a363c0d0950902e2042c66740a7ad02029a066d3051f09029e2d28507014e1ef43f68737279a0332053cf931c4a4bec7c240838106422a049c257009e0d442934083812a00941f380831cce09cc04a802500a60bcc1f68257045a149a041c5070b4a010ca34930b247e1cd429d8f8d0e0a5b146ea81a1018e020604b8bc88063025401285a5012602041f0823300623c048478d2716523f5c7c64031812602540408273046608bc136808319620a1c78b8e09006e00c42098e091e2e027c0d183cf014900c674d805d040a009478e835905e6014412b822d16523aa49d980a7019e06dc2f28bd300620474009878f265e5aac1f88493066e04cc7844083810605862a081118b4a4c2a041c09301022ca4012808104da020c1198d43007242c47ca80a702220b7c108872d21d643c411e83bd05d6089c24992e3213d0446049808104e60bcc0288257045a03be91293b2810714ec2a495268103025401283ed02c2020c01285a504da2acc1178233017e042c08880ef0a0e472c58b8c1f0ed6542439684d10a7a026c04c8f931e4a0674868815b0102055492e40efa5be3e52041cd73046632c41178e9b00ba00d40414093804a024c0c98f1c812703bc0498025173a06a404f81bb0fda1cdc9e687eb0eee1fcc1198cb08377169489885651c8e14ecb628f92835303bc9828093053e03bc7048e0d1e2e169422482b32d1a14ecb628ea883274c14077ceef004a41b4378802520da2e742d29131226a3e14b409052819b51a472c4093812a009404983ea817f00942d28d432cb2333a049c025045e08cc1368b9d1566058405f81bf260a0ecc1d68cb101263a6a05fc0250b4a41b47c296591ddd02560df80bf019a03bc1198381004a0252077c0ef017e20240df40ef81de03320b0c23304da0582066c0bf0466009413682f90b4a03340b0810b1a8632c458b88990a86349c2b58cce82c300942d28ded18f235cc5fc85430a8225346c740ef81be059431640bf82e206fc15a802507660eb444684cc812b13340b04083996235cc2d2810b025e020a049c3a315d63bba047c0250b4a) (ReplayFast.packedGroup 6 0x3bbc046850504623a6c78b813906ce1dbc94680ba827311242178e09066a3c2205dd0ef21a2019428f943d043e0fc415880ad891a0672050c71f0b5a275a024d5f70b5a4124a1e8f4e804357cc77840198466058c946848d0032256c52082d701e6100c5aa84af017d006603d800f090e123400c83a70752256c98280210d9a02ec05380a103e22cac035911302e90086531848709ee13d427e4019a51a29042468233011a256c024847500f6006409e95a323ee07ec0b784c702e61abc3588833094a02b40bf401994820ea41d3823314c6256c243848d0032167c9cb88d105960b5c0c480a68033256c52083a9091a121c1198a6303f6131c358801905ae029c079840304562d5200cc2d5059500562f98079075a17dc05f81cf002a0a6c19582a10d061a2407688e90a55005605f807907ce0eb40e780150d561184334845d003200841ca81390742062c89581b6802b01e41f380bf2236082c00a802100ee313a105c07907ce446c05f80af090e27845b791ef04cd082634681e884071d0410c41f7a71e189462641658cda010c25184d5025101e603c816507c24a3405f873f0265078e3398671008d074e405809f0ce219cc85b410fa3ae0f3c05f822f0579025639f80be80f3078c03c915d00f205941d181e303ee0dc41d483e100a24b9c05f815b046a28540db8161027e0d6c071848d090e058c08881d3033a020425583c080f34a3411781650746078c0fb828703fa0ea402882e901c6121c04080950d6201e4237409583ee038c088837107c2475c04a8485014a064c258810e83fb4a3405f41f787c20144a5483f707f6103c0ec818283c7014411683a302ca0dc41f092e708ea038c94688d1091a121c0408037081e025435786ad058204440e9864f0956058c187832304e2067437287f5097e17840f0c40314e9074e0b180f1080629ca01bc0bf015a033c0c9832d071a0bec14481cf006d043e231902c80f344ac5ec807901ef0c5c1e740cbace20672060c5c30945024e00e80c10c6e0aaa037d217242601ba047c2df2a31022e12780be810303dc04580810106024c37c810e810302040b1408b811e2bfc0454083981a032c0418403170107463c98d1283933bc47d593d320b9070665885ad196506feab5836e8027004c26d41bb80260a32000c013000106de00983608353004c0f041a1802612ca0cec0130941066e009834c82c7004c0b141938026178a0aec01302b9063e009825e8303004c0c0417f80260e720b8c013084905be00986c682c3004c20c415b8026102a09fc013080d04ce0098400825f004c1fc411980260f42088c013076d03de009856c81df004c1cb40d1802609da05fc013038102ee00980d0814f004c5b540a180262d8a049c0131379023e0098b188107004c5d240818dae03da01bc55d023100d60fe82c48063004c24581628053010c314920c804b106c22f849c803f123c8a5401384e65af40098171002606fc17c8235003e03fc1d6401fa44a007c028835101da218c242840f072a06fc0b2837105e611f416083a306ca004c11a8029006a0204012826d00621b7c243918d229a107c2319433204240940e980c9047e1ecc46f4035803e004c0df80310b4a0e0c09f823100520eb486b922508fa00c4207848510c6025c01a8a0f0efe1bdc75193431be900d601880250b4a3b247008f0309f6254200fc013003e05c4014401f8062169401a850121aa00dc01a807b003e009413685a51b9e023c55980831b91023e0128dcf0b4a3f5c6c54037806200d4280807b003e004c01285a5021626cca078fe9266a50ac0a5872f05ae318a01ac07b003e004c012826d0062169401b8035011e3bec27d80931d4e2acc62b8ef481272c7c8aa408f84da004c03d801f006e042c2d2805f025e5aa201bc031004a169481b8d631aea35a41ab93710a36017c4a887d71a9243bc9bc83891ad6113c5598d5f266216ec8c58d6d0b8217246bb829d1ac1007e009823505f203fa009c1bf006200942d2822f046600a400f8037011e0a4c14f82a12176244c04982050a3a53c49f3944700ba32dc842960d0fae1f840aa810d0212042c6ba8d611aee1d346a480bb0246170ca5d8d67074635a41ab855700264cc42c5817f02b5024e0128031122616940498d5d127e0282049c031004a169499a87350e5e1ddc86f853326e2024c4ca8f590e220e8c7a840938f26455c6bf83a31af9023e01b801f046600a411781bf006200940e985a5011e511c3f08737266a3b8c3758d64806f007c1198029045e06fc01880250b4a00dc0e9808f288e1f7c3f087770e6e4cd4771869b0191023e018802503a616947a18e8f00724cd439a872f0eee437c8ab85331e720e8c88b4037803e08cc014822f037e00c401285a505260a7c15089130126102401b80a702663a7c2999305011d029ea2388032c1a1f5c77990ef074611f42cb4093837e0a84012803112260a7c149801f046600a4117808105e609b42d28093288e200c3f087dd0e6e1fbc99a80a70746014426e846901dd029e7788dfd1d62170c4088eec81270a84012803112260a7c1498233045e0be42d28093026614cc9b8851709a6028499a93050e5a1ccc3ce87ef02220eb405380bf074104ce48987d70fbe1f8487787770e6e1fcc99a8e91014211f49bc8e9482230e8c7ac8e151022)) (q (ReplayFast.packedGroup 6 0x684531895b064a12b40224063a51a02fc27a851106fe17ec04485f7096e12642a585450e7e018c93f85250a15018605f926923a60342022c0a5028229045198c23014e03cc56981cc802b12dc00a8045090e2942022c045002a0182022c0150daa131c0ec84b7251a17dc24689c5290201148bc83fd02e101162fb9481025e10aa00ac6d52a96038c25b928f07ce0fbc0ec80af002a17dc24684892902381c12083ff13be02fa00ac0e307ce0fbc94781d92a9601ac00a80450be617ec0c04045aa965204097403194f2157c4af401581c60f9c1f780af251e076425b954b0daa47dc4318395293601ac02280310be617ec3b981ef002901ae36a9179064a01ba022c01b096e038c1f791f710c60e541f38025090e02bc94781d903aa552c36a8af1008a17cc2fd806b054e1a0c036837d0786099441e84a707c901b6135949e80d70a6c148921708520f4c3524045aa96038c1f791f710c60e5436a8031a902466434782ab02fe46c2012d5a917420aaa00dc6d523ee4a343d084c703aa076400d80af00620c948bc812b01be2e2c1e381b70931006e25b928d003601145c585f706f2011494686d5098e1e8425b8b8b0bee006c0ea80252205011600d80450f421b5426381d5220612dc94684f5004a119c8c58421012500962478171004a01962d080be808b1b5426381d5220612dc19085f70912108412682aa8037038c1f786d50f42131c0ea81d90b0a00c49468325279211642bc83c72206075c8fb8321008a02fc0db801b236e1aec0c780650d521392032d23909c61e9a022d24b022100c632c86930d2a17cc100845927fe167429083fe804300c400383ab070600a40158a9d008201140108162808b01940bc80450812382c2d6935b0f0101160328179126201140248f20808b01141b6877121be1dd43dc87ef138217a40fb85bd0b7e28bc2d685ab0b6228b40b58c070bde047c22d848080cb05e44988f111dde382478f8e0d145a40240b5961b06d204742dd93631e1100c6018800700522a74323806b1c12019478f406b800e00ac03d80491c16011c032c44500d500c6003802900563c4c0248f1080530104003802b0052249c018806d074a019404e90ad015a139c08a90a4815b001c020802b06be249c1d2809d215a138433680e71f225294242409d8c4a16b424d907680cb01040148065008200a43148007005601b41d28627210200c4021835f0cf6205c092872d214243441188f6f28222fa412782b10c2602fa036c06d0c4e18a42e5930f20dd01b60568625260a419a014c041000e00ac014806d013a02b62e5930f20c50276ae3920d2bb6205c26982310e6638648fc8f6480db001c32383a5000e04dc003914b0082064403680e3060901b68a587a680530104003864705560abc01482310dde176c6228547063a1e9a035c00722960e94035402980520e940038647229601ae05f9269023100a6014840900d601b49878e5880db47b41188e130a3a3702035c0070056145415591af103a0244118808f188a184c584820f017d00a60208007008601ac01485cb2bb608c470c4029800e14d41d28029036101ae020816b000e224a014c0290ffe08c40da40658c4e18a429a90b2809316b40b14041800e00ac0b186cd008201ec987800e808301ec007800706de10ec03d967b001d00c605a84090696189c73c401992d6100c1c8400780320ea401883e9000e0e9c0208065260a08cc03d800f075200c400383a70462058c07d872d21de0124201848d22ba0e42020c031046600641d4807b008201ac00783ef012208cc1d384c9251a08c405f829924d206744118035058e03e405c920480d74c140034041800e4c1401883a9003208cc03d800f07de0ea400c823308ce1324946820905561084620858702c500c601883a70466001c046833300f608c49468823017e49a40568040806300641d3803110c606e4a64806589ee0682020d305001d00c6003823300320e9c1d4807b2992119c264928d11a213dc15593050842003c6208030800f058c00c80072992001c11983a708ce13dc0d081891d8e4be41188e8d2cfe17d43858551049e0ac40cd80b10491001e04e823300320e9c03d8231000e003c3668e8d1e623b1c0b783e3251a019403580bf06d6093c9d14007846202742d6808d012200641d383a9027205bc0c48efb1d3a01046ba80af0666526c03680bb04d207e4003406d8ede0d9c03684bc800f43bc868943d030e0fc40038131029d01061d3809d0b5a062477d82311d3a01941d4813906aa02cc02087110ede02ec103826915663aaa0c4c231046600641d383a909924a3405f858709ee49a45ea819d050a151a09cc0211dce3a4494680bb0fae13dc4ee8ef2816708c404e85ad046600641d383a9001a0474ad083c5016602e494680bf049e099c35d86b10272008426484c7128a067209cc7110ede1dc486890df25363a4c74e92bd0c4a13dc74f409d874e0ea47778ef9027235cc0b78b750ede1de4877870704623a6ca1e8403157600441d383a91dde05bc09c8d7304663b3c77c8231013a3a6a0b7d61509ee219204ec065040a2dd4443876f013a02ec4628ea8827300641d38139015e033ca548abb10c602944ae95631c1104e61198ecf00320e9ca4d81391e3a0f8c2648497034e2aec4b5413984663b3c1d38ef90752) (q (ReplayFast.packedGroup 6 0xa453183ad090e03fc21083f101421012014c0050002145402a802880c34d0c8244029875a0fac04483f505160e4a00fcc7103a23452002c005003700048a5823502c2191c00d400fa29e57fa002c00100aa001411a807f002a4a34099813f031e024ca96839e800b4c1400080fb0e6a1bf45cc800520de344c7ed8e59268e059c9a1805d0ff641247a7884720b5001613280010b5a3f7472d8dc505ba3452000c001000e452c00f823300f6000403080070462003c002804b294a05444118832803f59c4000400f800a012c03d82330462000400380612296529405f800f020604dc0a895e51046067400a823903b60a9440786b28033001ca528862801f00041198018800308cc9468005009601ec982800f003e0cfc4c084d90001007e11b84ec800b08cc00280072296007c00282310052144c1d2807b00c202fc934967101de0672026d0650c5241b200fc005009a001c8a5823112b6001c015807b00c202fc1279305173a007c034862902d643b4709404d800a0066003807b00c202348a580bf009a058c0418018809b0eac01589ed06c613ac0268b7a80d3571c8328f4b00cf16b4b06404d87261cfa00fd06302d63962002c08f046200142548067046201ec004804d003e4a344c0401f802a4a3411b91ff017e14e41cc8266800b12a40348229009a5464236815f10fa1abc00a91d7003e28f41968004811f023c52840a78db64a3430780a7140e05fa047c08f2c7e03c403d9305107a003a047c0f1002a08c407c914b064e123c04780a514be02cc52a8a5d12b205645e08a2281f308c408980f1002a03e49d5817707dd03e605f813301e703440e39630814f4a344cf860f014e05fa078cbfb0db64a341148231017e00b409980d102ba58c407889e917661ba415340f1817e0574b18925b0e2d03be00a838a81db41b40778dc281d3000c085817c81cf14d418140e585a203a42ec886681af05b417f40c3a4d204ca05dc163147e4d843d8895881730d7ca8440b19f0e4c1475540ad806202fa040c489099612348e982e9046901ae07982ae806300c4088803102c6008c2468487000e11d40358269003101ae0b1801504d2109c04080ad00d6255c0a58a4f148e24dc2f080e726a618d4524406b815a058c25f88670ece100c4028a7700d629c2056c16303c204ea040c269014a02044b38a912b162932040c2690102058416f823481030c440b18427010100c605d8023006200740584081810218045134081814a0204a95895712d207744b0408182c6050493a95530f62593a018c015091a008c05d9269249609a4041806108ea121c1c1803101020e8c13d4031948a00c453f408182c60664040815280cb042c0e0403382c21e9a011c48d04d2121c4108269002a058c011848d27561554a0485df005e01e4243800708ea0eb48a0806510c60e54076936b2b86124442b8033173a020c056822f052e0b7c06882eb017221848c393050b5a072205cca4514fe2d7412a8a24815b129c5ae897e81070b3c0dd87a680cb001c03c83ad002a12349d58555090e07ec8eb80d7019e1bcc35683e7030643341fa83dc804709a40178079091a121c00a8197015a07ec05d91d701ae033c35783e700ca008c041889f0f4d020e91c80c3017225a452780831521008e1178023021e44ac2cd40bb891a09a41bc40ad81be00bc1348079017a121c00a886302c602940568a45150206f441a840314f6492c53740ad855a1084620408181ca04ec07380f0805f09a4040802f01be218c076839501f201e424380071882107c8c2924b09d22a1a040c02f10c603b41ca801501f201e42468487000e0a84a0483ad074206ec3d382ca805f03e403c848d090e001c0fd81b9005e0a84056815b04421bcc3d384a6805f123403c80f90372310401792390f4e0a141108546805f121c07c8079037200542468323000e00bc8eb86b1045e00741f3917902c6093c0688267010203f4a4b83ad0b5a0e8405d8517260a37042f0907080cb06540b194d914fe29e4522895f037a109c03240f980f21234243800714fe29e4522895f252e157a079d649054d03be8a88f8481cf17840e540e3817e093c07140bb973a3c7474e8ef1017632ca071d3db27dd02ee39e93ee817304042d085f907bd02ce0f681eb02a500b6ab3802c8163262c934406588060192056c2a10469029e15382af049620b204ed15d017d025605f831d069d024e0fd8352811346cc0c2969a80ff00540e2406f8c5237b2036c02303720aa2035c60108ee55ba032c1f506921d9c40287ad0e2a11ec0ab94e12d060c4c2af92870f62017c03f852d070e115488640639e264c1483240618082000a022cc971a2611346a240279b9e36ac6ba8c7b0a32356200dc7a7037d0056022928f03b2005425b928d0daa006c09980270d9215bc1928060804f123c099928d07a6019421b401b808a4a3c0ec81d7002a11642bc8571096e007494681a900361b548fb84672ce2018c0138111083e10d41eb87a680c70074946800708b215e40f795610f4e018c98c809480c70074001928d035202fc93485a11b7618bc21a810b0379011600a86d500c6011436a801500c6007494680bf09ea144400d873f020249a496785a127f6317c935813f15e24d5434284b71a6214ac4759636808b47dc0528015251a006c0b880ef2ce2) (ReplayFast.packedGroup 6 0x1c409e82a3008e170c0398d3f0d2e06940f1831b06322334a9f82eb02e65522038c001002200740248d3f003a0044000804918f6003c1ea8c9880cf00041018e471a810046007803900ce084439a8705002201c2049c19f27e501c600e8ded013e42c40d293f28023003c033809f0072084439a870f0e661fbc00889b3000a37846f38d95063e37bc15185091aad004623a800f00ce08bc05080110546007434b803904221cc43f382df05d20b3c0e98567239e14f429f810b0b5e01c406a4011801e019c11780a108ea0b940e183110072084439a87050e5a027c167810b01260dec9f9801102a6026c04c96d32322067c07a85608143141c01c82110e621f9c399875f0e5a434404f80051bce36546c28e470ce6440402e8c3f025237546c784d1043a093c3d282eb06324f4c44a81a31bb637342918d5680d74cd439a87050a020b0a033c043001e08bc033806a810710fca4a406ba66a1cbc86f87350e0a140400e806b05460b0c6f18df104c6361a035d3350e6a1c3c2808039000a140c6048de31b2e0e146ac406780864cd439790df0e661fbc39a86fd0e5a43bc007822f003a019c151806b0142020c7b440a1803a08bc00793350e6a1bf405082a3034a042c05c40a19e86020e02e8afa80d7140401c8db91be237a499b87c91b9e148c6ee4067803a140c51b4043a66a1cbc86f809c801f08bc172801d000a000414f82a1001e01e405f824f00d6010c64b8cdf1a8635140608d3c80870004021804719321ffc69c40438002020c66184090086019a041c0830ffe00140008cdb018234d2041c005000232146408c93192a170c28e85ad0c4614d4298406b800a00e440b87350e661c3c37e87ef00d6028404190ab1f76541474240a19ede42b43d78408810700e40418253000a3ed406090a4810700147148e79063e39fa035c039102e1cd437e872d21a20d7c9f7806b1ec602cc3358e1c80d71cb486893ef00720004041840900d6039c7b540838e5a43449f780a10cd6020c7b040a19c36020e3368282801f003c150801d053e00040418c971a8631e46a281151a79020e00782a1003a0a7c00090bb102e1cd438780050092011c63d8c9919c2048c0548d3e801f0a8400e829f000242ec40b87350e1e001404180a1001e42ac7dd8e852a0a42da007c0a101060a8400e829f000242ec40b872f21be1cd437e872d21a208bc172800f01673dc420487af215d003e007866b014b022c7b140a181060a8400e829f000242ec40b872f21be1cd4382835f013a02841618de11aae37bc2228818814300141618d948107020c05080a48153112c96440a58542007414f80012176205c39a86fd0e5a1d34868835f014a3a146f690b702161daca5d8e531f2a0bac8bc908e814b0294085811b15f5029611782e5003a022c6c340a1810611d405082a1003a0a7c00090bb102e1cd4382835f061e0b3c3c9810b0ed60dec9f9801102a6026c04c80b315b61ccc3f7872d0e9a170c5a3947f02aa03d417a81410b8d0286150801d053e000485d88170e5e437c04e8d571bde05946f3409d8b5a449c268930a81070b94150801d053e000485d88170e5a4344117800501063eec794808b81164fba041c22f0542007414f80012176205c39790df0e6a1c140418093800a1e4c0858e2910263ee2041c0051b2a206c6bc406b9eca4fbc69d400f9c3a098c73d40099aae26cc7424005800a020c004807929490026002808300f2014406c81ff0152003c13480090ffa04ba004c08301be001402880d9001e09a40c9835103fe0e540048001046a088443182af00d6144c24f830a81070024041829505be0b9405f80932a6e0274628830109de04ba04ec2e505be0ba4167827900620272049c0090106007411782e5017e093c14b8001052a42ec40b872d21a20ba404980a5002a02ec06d8073013e08fc050866b1e89036e4fb8b5c8177093c6c080a116ba54ac0a08e7927de324a050c07327de027a049c47505ca024a041c005000208d40508513001e09a411080bb000208d410d82792ce2020a05dc0152909003e004800e8143002405082af025a00140298001046a232cb1f80bf027e07ec25a40a1801206bc002401b868a01ca004c0050526000411a829b05320c3c13c801b0c8e028400480b506de05a44b3914b02c6086c0b0895712a60ae4a1740a18002191c11a8089a29600ca00dd28d003602fc0188001052608d410d82790105006e0008293046a4a340b04005800a006c134808905be0ba41678279101202760b18427020a288c51f8a5d12b224dc9319538800b11d4002801b04d20224049c2df05d20b3c018808f82c6109c0828a23147e29744ac89371c2e219a044c01b04f2000411a8221043609a404180311361020e0b18105144628fc4ac936110ce176415b407f944602ec0aa89588037006c17280be80c339640308d1280e301c406d401b800a0272007d63f017d001614c829b0526006c002800100fe4c14007407fa51a01fc0a9966b02c501fe4d8807e8037001400d400f801e000c687816b19150016149800480ff03cc05f4005a51a0014000823502b6063c05f8225004601a605e8a5102660ffc865801529d63534a7740298b5a344a002c293260a0014014802b00ab00c40fe4029800a00a400083b28053000411a80dd000a143410a87350f32)))) (q (q (ReplayFast.packedGroup 6 0xb62008c04300f2003c0048005002200f404f83a302c6003c00080392bf21cb43a690ef21d600144d98d951b9a017cb018403070e13442698b2f1b1e009650a81fc802301e401c95f90e5a43bc15289b31bde00941d18dcd00be580c0b18403070e13440088128804b0a9403c89b31bde005452f80118cda379a004c009004a033401c800f000a084439a86fd002200240178025010a003428081530e5e437c39987550eee1c3c396874d295e018c72d8fdd1f5601f450b8629099e5ab421f82db04fe1b3c201833d2bd900960078011001200bc01c800504221cd438780251f763a148558147087e42c2012c00f00220024012802f81ae45aa012c15312b600bc0858039001e000400282ab046a084439a86fd00220024042870f142e054c280807d03da065402d805900ae0034289872f21be1cb43a682a7061e25641b983b10a52011421f842d008e0f841ca835b004a426a023cd9717be36ac0d584cf02f609fa022c5131bc60f84853835b095a258a017c039001e084439a86fd00220024042800b12b6054c280872f21be1c1439690f1016a39ec31496ad0586483420190fd09a20eec734400980220024021800f005e001415582a7008a003c017800107662562022c00f0002144c0a98507007208d410887350dfa1c3c187800512b6021402c805b00fa285c0ca81ed008a02f402883e108ae07fc1a88529071a0dd44aa8963066205ec25681aa808b00e410887350dfa02143878a170216378421f8de6805f035c0b3836e804f2ce41a340098a0e00e410887350eee1fcc0218e59001e02d428380110072084439a86fd0e5a43c473c800901ae119423e80870016058c733840327d1004601c82110e6a1ddc9dd8010802f0c9c01780be802300e400780050556084439a870f0022005c7d58e5b1fba059c0a181950dfa41b49a1904b079a30bc5ce872d0e9a0a9c187806b0b324d1c6e28109021a016c1ca866920ba049c2198342802f011403c8011001e00e410887350dfa005c8088ded02ce238a00bc00f0002001411a801100f214040358dab004e0e8c3a28269002e20f2022c079002235640358e848023011c008800f00020014155803904221cbc86f87350dfa1c3c4d9809d02ea3ea472c8dc302ce01840a38143032a0e54334886080234a340078005055600443198363002d00a601c82110e5e437c00789b3013a36a200bc00f000a0aac3198639000208d415391ff002e281c0c78013105a0d1c11b80e0802302b400840098072084439790df013a0022008c00f000200141558475046a177c153830f02c2288c51f825514b9003e98282e5003a003c00080111a2a08bc7a8906d00722e74071401180224ef461c401180220a7c000804500e630e439682a3001e001466b8d170772332426f8001001e0114008829f00e60a8c68b922d0052080a022c045008f00e4170404580220a8c002804500da013cad1801105460014022806d001e00741f380af0419011600780392bf21cbc86f87350e0a141c04e82c31b85004602280110002003c0248d1280230044000800f01ba57e439a87770a0e1fca008c047001e141c00881690092516c1178f4e8023003c023822f00923d3c831805d001e00147d48123045e3d3c008800101ba57e4396874d0a0e0b9405f824f0d42134c13f82eb01a2008c0994047801e396400080dd2bf21cbc86f822f1036384a008c011008b000400780dd05c10046008800f0002344c000879318e10046023800f00020374afc87350eee011400887050f26024c04f4047801e000406e95f9045e1cbc86f8dc3103635f2008c0111cb10116150800f000201240238d13008a4c3a023c001001e0374afc87350eee141c3f982a1008e0b941178001001e0374afc872d0e9a141c00e80051b863d3c5728fa900ba0bac09184b920a602fc8bc824f01d9011e000800f01ba57e439a87770a0e1fcc72c4011800203748ab87931a9d003e00e8005000208bc0078011008e01cc03882a3057e01b41af916704261cb439890eb0fce0264041808a813300140008ce11a5251046684083a2ce00040399137000a00046958cd90772332a038c00100e601e400282ad0f3e020c6a18d371a7a141c038408380f2001400085010132338469c8d3f0242020c64c40998a0201e40008c390e621f9c04c8071226e3492038cc390e621f9c00280010ce64404647807119b102660008c931a6a041c691404780220a1c023408b800a019c7dc90b307723e4a033c673187e44047c64047801e00140088047013e01e4117801d055a1e7c0338f6d215642c4742805d02d2068c21f89b480cf144c01c95f90e6a1cc437e87e700ce022c7b387af1cfd022e28380050ce644047338fb100e3068c041406780f239e4852810721724222023c011050e0074117800f002201e499a87350dfa010c023870f0e5a4344172806700e205a40a28c031ed101c60458e1c80cf0074117801100f24cd4021872d21a20b940524047847e3d0c3d7903a807f19cc0694011801e08bc00e82cf000200440398047197e350c63c8071054600046a2866f18721cc43f387330ebe1cd4382803f0a0e001466f8a0d1a7a069426b8067018a031c18d84d10b121eaa038c011008e003c0008b13146d011e000801d001e004417482e5059e001445687330fde1d7c0248c7b19c2) (ReplayFast.packedGroup 6 0x2c0108299294a0022005c01505365294196819d122a00d2004c103008208c4025800728aa00d409b819c800b00142468001000a000c3238bb9054a17c461d815302c6056c4ad81ef2cd500160008003046a05840b187a70d99000e172800500120ba4001400985d200241178323000a0344099400385be000c23a82cf011d002600282df000600545004005815a000e1728233000202fc117824f000a000c151829f0016000404f80c900e65094772803b088203aa001c001017e08bc1278003000b3a5c7888f130f7e32b2001c003017e093c117800500060024005c2e9002a529406d40058002199414982a1000a31fc64e8c9f196a14742229174800b00043328169000a37cc8748408800708bc0018959000200544ad83b3294a0d94207837108fa54ac06480ab006d000ea52816302a60054a95800b05260a84001800100c9002e0008e8f0002032476e8073253208fa004c00100363b72001c001000631a2002c0010cca05a45864003800235246bb8d611ae646ec6b74001800200540e2800100220032000c01f0052000c0078001046a26c4004800f0002007c11a800d000a0b5400982a7071e4a340054013803e003406f801700050026001801f000200a41d64003801e000411a800900060014009874504d208849b04013803e00a4013800f0002007c0068009000a004c1538073009e0cecad1928d23ee028c5184013803e003c0008235001a037c193815b0046004c0c78068805300a4a3e800c80530034007800505521254155401f8002002400f93051a2a141c98280090002084c3978d1321be16b487c930a804f003c000800900062e7410993050e5e344c6878d0b21be098200fc00d001e001400f802700860a9a013c029001a0f840078001046a007c29480790012000c0118027011100a6007800d000a0aa42a982aa803f0004006807900510036004800f000a000411a800d002a02dc07d872d0e6a1d343bb801f005607a4233803109e60aac1d6918b263a4eec158827c803f003c00082350012000c00280390002003405b922d001e000405b80150012000c98281331a16344c20e863b031a143c68b400d8002003407d87350eee00249dd801e801b0034017800f000208d40048003229611fc01940398e8a474c1348bfb006500be0078001046a00141d1874523a609a4110800f00020024001848913010036000800d00530ec409b81328047003c0008235142a0252006c00f000208d40048003001a12349468032801b030c0fe40098012005400681c500230f8c94680bf0e7e04cc011802a801b003c000823500120054002800d005600a428780112d361d1412e82d280530024006802b2296003c0008235043600141548647061e05841a0400d801200540a4800c8023002405b803904221cbc86f87350e0a1bf439690ef260a00e49c28dc31b7a140499b400d801e000411a80390012084439a87770e0a1bf400a8005055602dc5cc81c509e6003407f80812576492c3f98011270a364c6e392531b7e222452e8467151500469c28d9c801b002400780b70072084439790df0e6a1c1437e9305270a00ba005c16100e90026014803d0022002401c800f000a000411a8b9d042a1cb4399872f21d61d343aa90df007e011498280631fba3eac8368465009a05b4267800b001a483416c827f09a20ac4175931d03be093c11d80b0808b003c000823500ee2e740028553055240743558259260a02c47d582ed039100fe01c8029007a2e7410a872f21be1cd437e872d21de0044982906d266e412a01ec009002200f401f91c7008701140679454807f003c0028553055100f603c800126f6003c0008079124e191c1d88a5c805300a40088039173a08549828735007e3712014c03904221cd437e8705005200f49c2800f02c60024152803904221cbc86f87330eaa1cd43dd86fd0e5a1d3400880051bda378c6cb8dab1b7240dc2d885ab02da119403784cf010e0b640068059021a09fc24182f105de281201ec029001e000411a8011124e191c0b1813b011203a2014c03904221cbc86f87350e0a1bf439690ef0012014c008803d0eda4e14014403d807a00e41088735007f1c1437e9384807b0d7c002800f001200e4108872f21be1ccc3f780111be237b46cb8dab0c4a163c9568dcf0a4637742188de8805337b46e79037266d00460148011001e000411a81fd049e2854134803d13624c1400880392bf21cb48758009000a294401f82a50086011404b80ab019e52b446c8f7e808b0bf41064043a60a04d4076403f801e4c140148011007257e439790df0c8e20f404e8fda807b00040148011075e030a014c00908ea004409e800f000208d40148863251a06b40a681b302c2056c0f38075075a01fa014c011136600a2017cdc71b3a370c2c78dbc80534c1401c95f90e5e437c04e8dc2802300240088049005e001400782a9238e027c01e8001046a00e4afc87310fce141c1df8029251a0f8412c8161017e019c39f80cb201500a60078001046a058c01c95f90e6a1bf439690f10a0e26cc0148de102da1194043800b08064fa46ea8c4b1bce00fc6c7402f8092004400482a50aa626cc0078647000208d401c95f90e5a43ac0178def0052093c1108a1504d24b5c94f8b711b1d00be39987550e6a1bf46d48de109ce2b640b68dcd022e)) (q (ReplayFast.packedGroup 3 0x2c41e8a5d10ce1d9c38a94e114ae5464511956b1541002e4ac8a3f03e6058c367822900f6004c5fd8a5714aa11e48f4936104b6012c0534003803a000a004c00b047e027c00481e50019005e003802a802700b40fe400180021b32008c73b03f9003e93581fc801b0004747400b80023b72004c001019100160018005001202440038943011a26841bb82a51772268405f83630c1608dc19682f7088d00260028231017e000c00480010122001c020800b05320a9454e85150f4e29ac01a83d900320f2c1f5400b802a0244003804100420a6c3d38035122a52941964009800a000c05f810324d2024411880070082) (q (ReplayFast.packedGroup 2 0x25645118a5d03e6579c2ec927c8017001c0028009806608d2003c00517f6058c0128013002208d4007821b147e04144ac8a2301ca295a002c00b008200343d382310016005c00280091046001c04894a502a100264f480150082001c048808d001203dc51e400dace2002e118807b02c628fc082895903e6) (ReplayFast.packedGroup 1 0x251a000c0b18007000a01540158000800b00140049671000f001c002800b02c608d410d8161147e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34172 : (runProg 6 (evenMask 217) (s34172,get4 s34172 0) p34172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h22 h36 h38 h40 h76 h82 h84 h86 h88 h90 h104 h106 h110 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7677,(R u1 Z3 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z5158 u38 38) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2029 u111 111),(R Z6215 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3024 63),(R Z7045 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z162 u20 20),Z4464,(R Z7795 u116 116),(R Z162 u20 20)⟩,⟨(R u90 Z1262 90),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2266 u36 36),Z6732,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3208,(R Z7168 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4798 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,(R Z5732 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z6834,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R (R Z7269 u82 82) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5002 u36 36) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u106 106),Z5827,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2803 u86 86),Z6927,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3647,(R Z7440 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7699,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R (R Z5341 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2133 u106 106),Z6491,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3084,Z7070,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z206 1),(R Z4578 u36 36),(R Z7841 u116 116),(R u1 Z206 1)⟩,⟨(R u90 Z1327 90),Z5603,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6752 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3235 63),(R Z7189 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4863 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1530,(R (R Z5755 u36 36) u38 38),Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6857,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7292 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z689,(R (R Z5027 u38 38) u76 76),Z689,Z689⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z6974,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,Z7576,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u22 22) u86 86),(R Z7728 u110 110),(R u1 Z42 1)⟩,⟨Z1064,(R (R (R Z5364 u22 22) u38 38) u86 86),Z1064,Z1064⟩,⟨Z2150,Z6611,Z2150,Z2150⟩,⟨(R Z3118 u116 116),Z7118,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z4692,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1382,Z5642,Z1382,Z1382⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z6777,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7226 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z472,Z4903,Z472,Z472⟩,⟨(R Z1627 u24 24),(R Z5777 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6880 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7350 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5075 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1899,(R Z6015 u110 110),Z1899,Z1899⟩,⟨(R u49 Z2920 49),(R Z6997 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,Z7633,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4280 u22 22) u38 38) u86 86),(R Z7759 u110 110),(R u1 Z101 1)⟩,⟨Z1167,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1167,Z1167⟩,⟨Z2219,(R Z6703 u116 116),Z2219,Z2219⟩,⟨(R u127 Z3164 127),(R Z7141 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4758 u36 36),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u90 Z1424 90),(R Z5712 u36 36),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2527 113),Z6816,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7245 u82 82) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5801 u38 38) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6904 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3613,(R Z7388 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),Z5135,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1957,Z6095,Z1957,Z1957⟩,⟨Z2977,(R Z7028 u116 116),Z2977,Z2977⟩,⟨Z3800,Z7654,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7681,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5167,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6227 u82 82),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3045 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4488 u106 106),(R Z7809 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨(R u90 Z1268 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 Z2274 112),Z6737,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3216,Z7172,Z3216,Z3216⟩⟩,⟨⟨(R u40 Z360 40),Z4837,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1496,(R Z5737 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2549 49),Z6838,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R (R Z7280 u82 82) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z648 79),(R Z5007 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u36 36),Z5835,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z6934,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R Z7457 u110 110),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4008,Z7703,(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R (R Z5349 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2138,Z6551,Z2138,Z2138⟩,⟨Z3091,(R Z7104 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z221 65),(R Z4604 u38 38),(R Z7845 u110 110),(R u65 Z221 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5612 u36 36),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2347 u111 111),(R Z6756 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3244 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4871 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1539 90),(R (R Z5761 u36 36) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2636 113),Z6861,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7330,Z3465,Z3465⟩⟩,⟨⟨Z694,(R Z5031 u76 76),Z694,Z694⟩,⟨Z1859,Z5915,Z1859,Z1859⟩,⟨(R u40 Z2862 40),(R Z6979 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3716,(R Z7594 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4164 u106 106),(R Z7738 u116 116),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R (R Z5368 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2154,Z6627,Z2154,Z2154⟩,⟨(R Z3122 u116 116),Z7123,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4738 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1390,Z5660,Z1390,Z1390⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6783,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R Z7230 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4910 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1631 u24 24),(R Z5782 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6884 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z7356,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,Z6031,Z1906,Z1906⟩,⟨(R u49 Z2932 49),Z7001,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3746,(R Z7639 u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4290 u22 22) u86 86),(R (R Z7763 u110 110) u116 116),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5387 u22 22) u38 38) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2230,(R Z6714 u82 82),Z2230,Z2230⟩,⟨Z3182,Z7150,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z309 15),Z4766,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5717 u38 38),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2531 113),Z6820,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7251 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z580,(R (R (R Z4951 u22 22) u76 76) u86 86),Z580,Z580⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5808 u38 38),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6908 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3618,(R Z7393 u110 110),Z3618,Z3618⟩⟩,⟨⟨Z758,Z5140,Z758,Z758⟩,⟨(R (R Z1972 u104 104) u110 110),Z6139,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2989 u26 26),(R Z7032 u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3814,Z7658,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7685 u116 116),(R u1 Z12 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5175 u106 106),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2090,Z6311,Z2090,Z2090⟩,⟨(R u127 Z3056 127),Z7057,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u84 Z183 84),Z4524,(R Z7816 u116 116),(R u84 Z183 84)⟩,⟨Z1287,(R (R Z5417 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,⟨Z3225,(R Z7178 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u88 Z385 88),(R Z4852 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1503,Z5742,Z1503,Z1503⟩,⟨(R u113 Z2573 113),(R Z6844 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R (R Z7284 u82 82) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5013 u36 36) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,(R Z5842 u106 106),Z1799,Z1799⟩,⟨(R u127 Z2834 127),Z6945,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3689,(R Z7480 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4072 u76 76),Z7711,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2142,Z6563,Z2142,Z2142⟩,⟨Z3096,Z7109,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z232 65),(R Z4622 u106 106),(R (R Z7849 u110 110) u116 116),(R u65 Z232 65)⟩,⟨Z1341,(R Z5623 u38 38),Z1341,Z1341⟩,⟨Z2367,(R (R Z6761 u82 82) u116 116),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7217 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4884 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5766 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),Z6872,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R Z5039 u76 76) u106 106),Z705,Z705⟩,⟨(R (R Z1869 u104 104) u116 116),Z5959,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u40 Z2876 40),Z6983,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3724,(R Z7609 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4254 u22 22) u86 86),(R Z7744 u110 110),(R u65 Z68 65)⟩,⟨Z1148,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1148,Z1148⟩,⟨Z2191,Z6671,Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z7127,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z284,(R Z4745 u76 76),Z284,Z284⟩,⟨Z1400,Z5693,Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z6791,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7236 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4920 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),(R Z5791 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2733 113),Z6892,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z7360,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5083 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1913,Z6063,Z1913,Z1913⟩,⟨(R u113 Z2947 113),Z7008,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,Z7643,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4308 u22 22) u86 86),Z7768,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5391 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2240 u111 111),Z6721,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3196,(R Z7160 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4788 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1454,(R Z5723 u38 38),Z1454,Z1454⟩,⟨(R u113 Z2536 113),(R Z6825 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7255 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z588,(R Z4983 u76 76),Z588,Z588⟩,⟨Z1750,(R Z5817 u106 106),Z1750,Z1750⟩,⟨Z2787,(R (R Z6913 u82 82) u110 110),Z2787,Z2787⟩,⟨Z3633,Z7397,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z763 15),Z5147,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z6163,Z1977,Z1977⟩,⟨(R u90 Z2995 90),Z7036,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3823,(R Z7663 u110 110),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7693 u110 110),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5191,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2121,Z6443,Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z7063,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4548,(R (R Z7837 u110 110) u116 116),(R u1 Z195 1)⟩,⟨(R u90 Z1320 90),(R Z5598 u36 36),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2318,Z6746,Z2318,Z2318⟩,⟨(R Z3229 u110 110),(R (R Z7184 u82 82) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u88 Z396 88),Z4857,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5751,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),Z6848,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R (R Z7288 u82 82) u110 110),Z3451,Z3451⟩⟩,⟨⟨Z680,(R (R Z5019 u36 36) u76 76),Z680,Z680⟩,⟨Z1812,(R Z5851 u106 106),Z1812,Z1812⟩,⟨(R u127 Z2846 127),Z6970,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,Z7488,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4088 u38 38) u76 76),(R Z7724 u116 116),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),(R (R Z5360 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2146,(R Z6587 u110 110),Z2146,Z2146⟩,⟨Z3109,(R Z7114 u110 110),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z239 65),(R Z4652 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1363,(R Z5636 u106 106),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6769,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7222 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4892,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5771 u36 36) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6876,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3498,Z7343,Z3498,Z3498⟩⟩,⟨⟨Z714,(R Z5045 u76 76),Z714,Z714⟩,⟨(R Z1893 u38 38),Z5999,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6990,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3729,(R (R Z7627 u110 110) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4272 u22 22) u86 86),(R Z7755 u110 110),(R u1 Z89 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,Z6687,Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z7134 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4752 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5708 u36 36) u38 38),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2522 49),Z6810,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3295 127),(R Z7240 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5796 u38 38) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,Z7368,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),(R Z5120 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,Z6083,Z1920,Z1920⟩,⟨(R u113 Z2956 113),(R Z7023 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,(R Z7648 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R Z4344 u106 106),(R (R Z7791 u110 110) u116 116),Z139⟩,⟨Z1235,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2246,(R Z6728 u116 116),Z2246,Z2246⟩,⟨Z3200,(R Z7164 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4793 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,Z5727,Z1479,Z1479⟩,⟨Z2541,Z6829,Z2541,Z2541⟩,⟨Z3352,(R (R Z7262 u82 82) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4988 u76 76),Z618,Z618⟩,⟨(R Z1759 u106 106),(R Z5822 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2796,Z6919,Z2796,Z2796⟩,⟨Z3641,Z7429,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z787 79),(R Z5152 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6195 u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u90 Z3006 90),(R Z7041 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3843,Z7673,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7678 u110 110),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5159 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2040 40),(R (R Z6219 u82 82) u110 110),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3025 63),(R Z7047 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4470,Z7796,(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1264 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6733,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3210,(R Z7169 u110 110),Z3210,Z3210⟩⟩,⟨⟨Z349,Z4827,Z349,Z349⟩,⟨Z1491,(R Z5733 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R Z6835 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7270 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5003 u38 38) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R Z2804 u86 86),(R Z6928 u110 110),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3649,(R Z7441 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,Z7700,(R u65 Z26 65)⟩,⟨(R u84 Z949 84),(R (R (R Z5342 u22 22) u36 36) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2134 u106 106),Z6535,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,Z7071,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z207 1),(R Z4592 u38 38),Z7842,(R u1 Z207 1)⟩,⟨(R u90 Z1330 90),Z5605,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6753 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3239 63),(R Z7190 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4865 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1532 90),(R (R Z5758 u36 36) u38 38),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),Z6858,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7297,Z3462,Z3462⟩⟩,⟨⟨Z690,(R (R Z5028 u38 38) u76 76),Z690,Z690⟩,⟨Z1846,Z5860,Z1846,Z1846⟩,⟨Z2855,Z6976,Z2855,Z2855⟩,⟨Z3703,Z7577,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4127 u22 22) u86 86),(R Z7730 u116 116),(R u1 Z43 1)⟩,⟨Z1069,(R (R Z5365 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2151,(R Z6615 u110 110),Z2151,Z2151⟩,⟨(R Z3119 u116 116),Z7119,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4708,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1387,Z5650,Z1387,Z1387⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z6778,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3264,(R Z7227 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1628 u24 24),(R Z5778 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6881 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,Z7351,Z3519,Z3519⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5076 u22 22) u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1900,(R Z6019 u116 116),Z1900,Z1900⟩,⟨(R u49 Z2921 49),(R Z6998 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3742,Z7634,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4282 u22 22) u86 86),(R Z7760 u116 116),(R u1 Z103 1)⟩,⟨Z1168,(R (R (R (R Z5383 u22 22) u38 38) u86 86) u106 106),Z1168,Z1168⟩,⟨Z2223,(R Z6707 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4761 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u84 Z1429 84),(R Z5714 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2528 113),Z6817,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7246 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5804 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6905 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3614,Z7390,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),Z5136,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1960,Z6099,Z1960,Z1960⟩,⟨Z2986,Z7029,Z2986,Z2986⟩,⟨Z3810,Z7655,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3864,(R (R Z7682 u110 110) u116 116),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5169,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z6231 u82 82),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3049 127),(R Z7051 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u84 Z173 84),Z4496,(R (R Z7812 u110 110) u116 116),(R u84 Z173 84)⟩,⟨(R u90 Z1271 90),(R (R Z5410 u22 22) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2276,Z6738,Z2276,Z2276⟩,⟨Z3218,(R Z7175 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u40 Z366 40),Z4838,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1497,Z5738,Z1497,Z1497⟩,⟨(R u49 Z2550 49),Z6839,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3413,(R Z7281 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z656 79),(R Z5009 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5836,Z1796,Z1796⟩,⟨(R u63 Z2821 63),Z6937,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3665,(R Z7464 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u38 38),Z7704,(R u65 Z30 65)⟩,⟨(R u84 Z953 84),(R (R Z5350 u22 22) u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2139,(R Z6555 u110 110),Z2139,Z2139⟩,⟨Z3092,Z7106,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z225 65),(R Z4610 u38 38),(R Z7846 u116 116),(R u65 Z225 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5615 u36 36),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2354,(R Z6758 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z7200 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4873 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1545 90),(R Z5762 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2645 u116 116),Z6862,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3467,Z7331,Z3467,Z3467⟩⟩,⟨⟨Z695,(R Z5033 u76 76),Z695,Z695⟩,⟨(R (R Z1865 u104 104) u116 116),Z5947,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u40 Z2865 40),Z6980,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3718,Z7595,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4168,Z7739,(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R (R Z5370 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2155,(R Z6659 u110 110),Z2155,Z2155⟩,⟨(R Z3123 u116 116),(R Z7124 u110 110),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z275,(R Z4739 u76 76),Z275,Z275⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6785,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7233 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4913 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u88 Z1643 88),(R Z5786 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2727 113),Z6889,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,Z7357,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5080 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1907,(R Z6035 u82 82),Z1907,Z1907⟩,⟨(R u113 Z2940 113),(R Z7005 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3747,(R Z7640 u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4294 u22 22) u86 86),(R Z7765 u110 110),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5388 u22 22) u38 38) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2236 u111 111),Z6715,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3188,Z7151,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z315 15),Z4767,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1447,(R (R Z5718 u38 38) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6821,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R Z7252 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z581,(R Z4980 u76 76),Z581,Z581⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5814 u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6909 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3619,(R Z7394 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z759 15),(R Z5141 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1973 u104 104),Z6151,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2990 u26 26),(R Z7033 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3816,Z7659,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7686 u116 116),(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5176 u106 106),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2104,Z6331,Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z7058,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u84 Z186 84),Z4530,Z7817,(R u84 Z186 84)⟩,⟨(R u90 Z1315 90),(R Z5436 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2300,Z6743,Z2300,Z2300⟩,⟨(R Z3226 u110 110),(R Z7179 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z390,Z4853,Z390,Z390⟩,⟨Z1504,Z5744,Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z6845 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7285 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,(R Z5844 u106 106),Z1800,Z1800⟩,⟨(R u127 Z2837 127),Z6961,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3690,(R (R Z7483 u110 110) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4080 u76 76),Z7718,Z35⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5354 u22 22) u38 38) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2143,Z6567,Z2143,Z2143⟩,⟨Z3100,Z7110,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z233 65),(R Z4624 u106 106),(R (R Z7850 u110 110) u116 116),(R u65 Z233 65)⟩,⟨Z1343,(R Z5624 u38 38),Z1343,Z1343⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6762 u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3252 127),(R Z7218 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4887 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5767 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6873,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3493,Z7338,Z3493,Z3493⟩⟩,⟨⟨Z708,(R (R Z5040 u76 76) u106 106),Z708,Z708⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5963 u82 82),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),Z6986,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3725,Z7611,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4262 u22 22) u86 86),(R Z7745 u116 116),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5374 u22 22) u36 36) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,(R Z6675 u110 110),Z2198,Z2198⟩,⟨(R u63 Z3140 63),Z7131,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z286,(R Z4746 u76 76),Z286,Z286⟩,⟨Z1401,Z5700,Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6792,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7237 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z512,(R (R (R Z4939 u22 22) u76 76) u86 86),Z512,Z512⟩,⟨Z1655,(R Z5793 u38 38),Z1655,Z1655⟩,⟨(R u113 Z2738 113),Z6895,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,Z7361,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5085 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1917,Z6067,Z1917,Z1917⟩,⟨(R u113 Z2952 113),(R Z7012 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3765,Z7644,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4310 u22 22) u86 86),(R Z7783 u110 110),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5392 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2241 u111 111),Z6722,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1470,(R Z5724 u38 38),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6826 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z7256 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z589,(R (R Z4984 u76 76) u106 106),Z589,Z589⟩,⟨Z1751,(R Z5818 u106 106),Z1751,Z1751⟩,⟨Z2790,(R (R Z6914 u82 82) u116 116),Z2790,Z2790⟩,⟨Z3635,Z7422,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5148 u36 36) u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1978 40),Z6166,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u90 Z2998 90),(R Z7037 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3830,(R Z7664 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7694 u116 116),(R u65 Z22 65)⟩,⟨Z917,Z5192,Z917,Z917⟩,⟨Z2122,Z6446,Z2122,Z2122⟩,⟨Z3068,(R Z7064 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4556 u36 36) u38 38),(R Z7838 u110 110),(R u1 Z199 1)⟩,⟨(R u90 Z1321 90),(R Z5599 u38 38),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2319,Z6747,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4858,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5752,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),(R Z6852 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R Z7289 u82 82) u110 110),Z3452,Z3452⟩⟩,⟨⟨Z682,(R (R Z5020 u36 36) u76 76),Z682,Z682⟩,⟨Z1813,(R Z5852 u106 106),Z1813,Z1813⟩,⟨(R u127 Z2847 127),Z6971,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,Z7567,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4096 u76 76) u106 106),Z7725,(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R (R Z5361 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2147,Z6595,Z2147,Z2147⟩,⟨Z3110,(R Z7115 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z244,(R Z4656 u106 106),Z244,Z244⟩,⟨Z1364,(R Z5637 u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6773,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z455,Z4893,Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5772 u36 36) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6877,Z2700,Z2700⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩,⟨⟨Z718,(R Z5054 u76 76),Z718,Z718⟩,⟨(R Z1894 u38 38),Z6007,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z6991,Z2912,Z2912⟩,⟨Z3730,(R Z7630 u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z7756 u116 116),(R u1 Z90 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2215,(R (R Z6691 u110 110) u116 116),Z2215,Z2215⟩,⟨(R u127 Z3154 127),Z7135,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z295,Z4755,Z295,Z295⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5709 u36 36),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),Z6813,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7242 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5797 u38 38) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,Z7369,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z745 79),Z5125,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,(R Z6087 u110 110),Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R Z7024 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3795,(R Z7649 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,Z4428,(R Z7792 u110 110),Z141⟩,⟨Z1247,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1247,Z1247⟩,⟨Z2252,Z6729,Z2252,Z2252⟩,⟨Z3201,Z7165,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4794 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1480,Z5729,Z1480,Z1480⟩,⟨(R u49 Z2542 49),Z6830,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R Z7263 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z621 15),(R Z4989 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1760 u106 106),Z5823,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2800,Z6921,Z2800,Z2800⟩,⟨Z3642,(R Z7431 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5154 u36 36),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6199 u82 82),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u90 Z3009 90),(R Z7042 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3847,(R Z7674 u110 110),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7679 u116 116),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5165 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R Z6223 u82 82) u116 116),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3035 63),(R Z7048 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4480 u38 38),(R Z7804 u110 110),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1265 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2268 u36 36) u48 48),Z6735,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3212,(R Z7170 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z353,Z4832,Z353,Z353⟩,⟨Z1494,(R Z5735 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2547 49),(R Z6836 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7271 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),(R Z5004 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),Z5830,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2805 u86 86),(R Z6929 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3651,(R Z7450 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3911 u22 22) u86 86),(R Z7701 u110 110),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2135,Z6539,Z2135,Z2135⟩,⟨Z3086,(R Z7079 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4596 u38 38) u106 106),(R (R Z7843 u110 110) u116 116),(R u1 Z211 1)⟩,⟨(R u90 Z1333 90),Z5606,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6754 u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3241 63),(R Z7191 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4867 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1533 90),(R (R Z5759 u36 36) u38 38),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),(R Z6859 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R Z7304 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z691,(R (R Z5029 u76 76) u106 106),Z691,Z691⟩,⟨Z1848,Z5861,Z1848,Z1848⟩,⟨Z2859,Z6977,Z2859,Z2859⟩,⟨Z3704,Z7583,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R Z7731 u116 116),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2152,(R Z6619 u116 116),Z2152,Z2152⟩,⟨Z3120,Z7120,Z3120,Z3120⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4733 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1388,Z5655,Z1388,Z1388⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6781,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u63 Z3265 63),(R Z7228 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4908 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1629,(R Z5780 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2712 49),(R Z6882 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3521,Z7352,Z3521,Z3521⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5077 u22 22) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1901,Z6023,Z1901,Z1901⟩,⟨(R u49 Z2929 49),Z6999,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3743,Z7635,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7761,(R u1 Z104 1)⟩,⟨Z1171,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1171,Z1171⟩,⟨Z2224,Z6711,Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z7146,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z300,Z4762,Z300,Z300⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5715 u36 36),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2529 113),Z6818,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7247 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,(R Z5805 u38 38),Z1712,Z1712⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6906 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3615,Z7391,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z754 79),(R Z5138 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1969,(R Z6103 u82 82),Z1969,Z1969⟩,⟨(R Z2987 u26 26),Z7030,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3811,(R Z7656 u110 110),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R Z7683 u110 110),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5170,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z6287,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z7052 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u84 Z177 84),Z4512,(R Z7814 u110 110),(R u84 Z177 84)⟩,⟨Z1273,(R (R Z5415 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u112 Z2285 112),Z6739,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3221,(R Z7176 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u40 Z371 40),Z4848,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1499,Z5740,Z1499,Z1499⟩,⟨(R u49 Z2551 49),Z6842,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z7282 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z5011 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,Z5837,Z1797,Z1797⟩,⟨(R u63 Z2826 63),(R Z6942 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3666,(R Z7465 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u76 76),(R Z7708 u110 110),(R u65 Z31 65)⟩,⟨Z969,(R (R Z5351 u22 22) u86 86),Z969,Z969⟩,⟨Z2140,(R Z6559 u116 116),Z2140,Z2140⟩,⟨Z3093,Z7107,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z226 65),(R Z4616 u38 38),(R Z7847 u116 116),(R u65 Z226 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5616 u36 36),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2355,(R Z6759 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z7215 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4874 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1550 u86 86),(R Z5763 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2652,(R Z6870 u110 110),Z2652,Z2652⟩,⟨Z3488,Z7332,Z3488,Z3488⟩⟩,⟨⟨Z702,(R Z5034 u76 76),Z702,Z702⟩,⟨(R (R Z1867 u104 104) u116 116),Z5951,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u40 Z2871 40),Z6981,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3719,Z7596,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,Z7740,(R u65 Z65 65)⟩,⟨Z1075,(R (R Z5371 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2156,(R Z6663 u116 116),Z2156,Z2156⟩,⟨Z3124,(R Z7125 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z277,(R Z4740 u76 76),Z277,Z277⟩,⟨Z1393,Z5686,Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R Z6789 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R (R Z7234 u82 82) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4914 u76 76) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u88 Z1646 88),(R Z5788 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2731 113),Z6890,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7358 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1911,Z6039,Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R Z7006 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3749,Z7641,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4302 u22 22) u86 86),(R Z7766 u116 116),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5389 u22 22) u38 38) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2237 u111 111),Z6719,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3194,Z7158,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4784 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1452,(R Z5719 u38 38),Z1452,Z1452⟩,⟨(R u113 Z2534 113),Z6823,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z7253 u82 82) u110 110),Z3324,Z3324⟩⟩,⟨⟨Z585,(R (R Z4981 u36 36) u76 76),Z585,Z585⟩,⟨(R Z1736 u36 36),(R Z5815 u38 38),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2781,(R Z6911 u82 82),Z2781,Z2781⟩,⟨Z3620,(R Z7395 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),Z5145,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6155 u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2991 u26 26),(R Z7034 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3817,Z7661,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,Z7687,(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5177 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2107,(R Z6335 u110 110),Z2107,Z2107⟩,⟨(R u127 Z3061 127),Z7059,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4532,(R Z7833 u110 110),(R Z189 u76 76)⟩,⟨(R u90 Z1317 90),(R Z5457 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2312,(R Z6744 u110 110),Z2312,Z2312⟩,⟨(R Z3227 u110 110),(R Z7180 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u88 Z391 88),Z4854,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1510,Z5745,Z1510,Z1510⟩,⟨(R (R Z2593 u82 82) u116 116),Z6846,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,(R Z7286 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z671,(R (R Z5015 u36 36) u76 76),Z671,Z671⟩,⟨Z1808,(R Z5845 u106 106),Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z6968 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3691,(R Z7486 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4084 u36 36) u76 76),(R Z7720 u116 116),(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5355 u22 22) u86 86),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2144,Z6571,Z2144,Z2144⟩,⟨Z3101,Z7112,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z237 65),Z4632,(R Z7851 u110 110),(R u65 Z237 65)⟩,⟨Z1361,(R Z5625 u106 106),Z1361,Z1361⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6763 u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7219 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4888 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5768 u36 36) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6874 u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3495,(R Z7340 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z709,(R (R Z5041 u76 76) u106 106),Z709,Z709⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨(R u88 Z2889 88),(R Z6988 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3726,(R Z7624 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4266 u22 22) u86 86),Z7747,(R Z87 u82 82)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2211,(R Z6679 u116 116),Z2211,Z2211⟩,⟨(R u127 Z3151 127),Z7132,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z288,(R Z4749 u76 76),Z288,Z288⟩,⟨Z1404,Z5706,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z6806,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7238 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5794 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6897 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,Z7362,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5086 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1918,Z6071,Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R Z7013 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,Z7646,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4312 u22 22) u86 86),Z7786,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2242,Z6723,Z2242,Z2242⟩,⟨Z3198,Z7162,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4790 u22 22) u38 38) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1471,(R Z5725 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2538 113),Z6827,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z7257 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z590,(R Z4985 u76 76),Z590,Z590⟩,⟨Z1754,(R Z5820 u106 106),Z1754,Z1754⟩,⟨Z2791,(R Z6915 u82 82),Z2791,Z2791⟩,⟨Z3637,Z7423,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z766 15),(R Z5149 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,Z6167,Z2015,Z2015⟩,⟨Z3002,(R Z7038 u82 82),Z3002,Z3002⟩,⟨Z3831,Z7665,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7695,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),Z6474,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z7066,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4564 u36 36) u106 106),(R Z7839 u110 110),(R u1 Z200 1)⟩,⟨(R u90 Z1324 90),Z5600,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R Z6748 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7186 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z406,(R (R Z4859 u36 36) u38 38),Z406,Z406⟩,⟨(R u90 Z1527 90),(R (R Z5753 u36 36) u38 38),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2598 49),(R Z6853 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7290 u82 82) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z686,(R (R Z5021 u38 38) u76 76),Z686,Z686⟩,⟨Z1814,Z5854,Z1814,Z1814⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,Z7573,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u76 76),Z7726,(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),(R (R Z5362 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2148,Z6599,Z2148,Z2148⟩,⟨Z3113,Z7116,Z3113,Z3113⟩⟩,⟨⟨Z247,(R Z4672 u106 106),Z247,Z247⟩,⟨Z1366,Z5638,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6775 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z459,Z4896,Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5773 u36 36) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z6878 u110 110) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3505,Z7348,Z3505,Z3505⟩⟩,⟨⟨(R Z719 u110 110),(R Z5055 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1896 u38 38),Z6011,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2914 49),Z6992,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3732,(R Z7631 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4276 u22 22) u36 36) u86 86),Z7757,(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,(R Z6695 u110 110),Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4756,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1421 90),(R (R Z5710 u36 36) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2525 113),(R Z6814 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z7243 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5799 u38 38) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R Z6901 u82 82),Z2750,Z2750⟩,⟨Z3595,(R Z7373 u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),Z5130,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z6091 u116 116),Z1923,Z1923⟩,⟨Z2961,Z7025,Z2961,Z2961⟩,⟨Z3797,Z7650,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z146,(R Z4436 u38 38),(R Z7793 u110 110),Z146⟩,⟨(R Z1259 u26 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2258,Z6730,Z2258,Z2258⟩,⟨Z3202,Z7166,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4796 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1481,Z5730,Z1481,Z1481⟩,⟨(R u49 Z2543 49),Z6831,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R Z7264 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R Z4991 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1761,Z5825,Z1761,Z1761⟩,⟨(R Z2801 u86 86),Z6922,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3644,Z7432,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z792 79),(R Z5156 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6203 u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),(R Z7043 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3848,(R Z7675 u116 116),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,Z7680,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5166,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z6225 u82 82),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4484,Z7807,(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 Z2273 112),Z6736,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3214,(R Z7171 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u40 Z357 40),Z4836,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1495,(R Z5736 u106 106),Z1495,Z1495⟩,⟨(R u49 Z2548 49),Z6837,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R Z7279 u82 82) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),(R Z5006 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u36 36),Z5831,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z6930,Z2806,Z2806⟩,⟨Z3661,Z7451,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3986 u22 22) u86 86),(R Z7702 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),(R (R Z5346 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2137,Z6547,Z2137,Z2137⟩,⟨Z3087,Z7081,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z213 1),(R Z4600 u38 38),(R Z7844 u110 110),(R u1 Z213 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5611 u36 36),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6755 u82 82),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3242 63),(R Z7193 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4869 u38 38) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1538 90),(R (R Z5760 u36 36) u38 38),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2635 113),(R Z6860 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7322,Z3464,Z3464⟩⟩,⟨⟨Z692,(R Z5030 u76 76),Z692,Z692⟩,⟨Z1853,Z5872,Z1853,Z1853⟩,⟨Z2860,(R Z6978 u110 110),Z2860,Z2860⟩,⟨Z3706,(R Z7585 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u38 38),(R Z7737 u110 110),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R (R Z5367 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2153,Z6623,Z2153,Z2153⟩,⟨(R Z3121 u116 116),Z7122,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1389,(R Z5656 u106 106),Z1389,Z1389⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z6782,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R Z7229 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4909 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1630 u24 24),(R Z5781 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),Z6883,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,Z7353,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,Z6027,Z1905,Z1905⟩,⟨(R u49 Z2930 49),Z7000,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3745,Z7638,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4288 u22 22) u86 86) u106 106),Z7762,(R u65 Z115 65)⟩,⟨Z1181,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1181,Z1181⟩,⟨Z2229,Z6713,Z2229,Z2229⟩,⟨Z3177,(R Z7149 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z308 15),Z4763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1433 90),(R Z5716 u36 36),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2530 113),Z6819,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7248 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z579,(R (R (R Z4950 u22 22) u76 76) u86 86),Z579,Z579⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5806 u38 38),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6907 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3616,(R (R Z7392 u110 110) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5139 u38 38),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6131,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2988 u26 26),(R (R Z7031 u110 110) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3813,(R Z7657 u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R Z7684 u110 110),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,Z6291,Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z7056,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4520 u38 38),(R Z7815 u116 116),(R u84 Z179 84)⟩,⟨Z1274,(R (R Z5416 u22 22) u86 86),Z1274,Z1274⟩,⟨(R (R Z2292 u76 76) u106 106),Z6740,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3224 u110 110),(R Z7177 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4849 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1500,Z5741,Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z6843,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R (R Z7283 u82 82) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,(R Z5838 u106 106),Z1798,Z1798⟩,⟨Z2829,(R Z6943 u116 116),Z2829,Z2829⟩,⟨Z3670,Z7467,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7709 u116 116),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5352 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2141,Z6561,Z2141,Z2141⟩,⟨Z3094,Z7108,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z227 65),(R Z4620 u38 38),Z7848,(R u65 Z227 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5618 u38 38) u106 106),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2358,(R (R Z6760 u82 82) u110 110),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7216 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4877,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5765 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6871 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3489,Z7333,Z3489,Z3489⟩⟩,⟨⟨Z703,(R Z5035 u76 76),Z703,Z703⟩,⟨(R Z1868 u116 116),Z5955,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u40 Z2873 40),Z6982,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3722,Z7604,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4188,Z7742,(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5372 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2189,Z6667,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7126,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z282,(R (R Z4744 u76 76) u106 106),Z282,Z282⟩,⟨Z1394,(R Z5692 u106 106),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z6790 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4919 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u88 Z1647 88),(R (R Z5789 u38 38) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2732 113),Z6891,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R Z7359 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5082 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,Z6043,Z1912,Z1912⟩,⟨(R u113 Z2946 113),Z7007,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3756,Z7642,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4306 u22 22) u86 86),(R Z7767 u116 116),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2238 u111 111),Z6720,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3195,(R Z7159 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4786 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1453,(R Z5722 u38 38),Z1453,Z1453⟩,⟨(R u113 Z2535 113),Z6824,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R Z7254 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z586,(R (R Z4982 u38 38) u76 76),Z586,Z586⟩,⟨(R Z1737 u38 38),(R Z5816 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2782,(R Z6912 u82 82),Z2782,Z2782⟩,⟨Z3632,(R Z7396 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z761 15),Z5146,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6159 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2992,(R Z7035 u116 116),Z2992,Z2992⟩,⟨Z3820,Z7662,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,Z7691,(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5178,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2108,Z6343,Z2108,Z2108⟩,⟨(R u127 Z3062 127),Z7062,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,Z4544,Z7836,Z194⟩,⟨(R u90 Z1318 90),Z5593,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2314,(R Z6745 u116 116),Z2314,Z2314⟩,⟨(R Z3228 u110 110),(R Z7183 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u88 Z393 88),Z4856,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1516,Z5750,Z1516,Z1516⟩,⟨Z2594,Z6847,Z2594,Z2594⟩,⟨Z3437,(R (R (R Z7287 u82 82) u110 110) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z676,(R (R Z5016 u36 36) u76 76),Z676,Z676⟩,⟨Z1809,(R Z5850 u106 106),Z1809,Z1809⟩,⟨(R u127 Z2841 127),Z6969,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3692,(R Z7487 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4086 u38 38) u76 76),Z7722,(R u1 Z37 1)⟩,⟨Z1037,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1037,Z1037⟩,⟨Z2145,Z6583,Z2145,Z2145⟩,⟨Z3107,Z7113,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z238 65),Z4648,(R Z7852 u116 116),(R u65 Z238 65)⟩,⟨Z1362,Z5630,Z1362,Z1362⟩,⟨(R (R Z2372 u38 38) u48 48),Z6768,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3254 127),(R Z7221 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4889,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5769 u36 36) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6875 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3496,Z7341,Z3496,Z3496⟩⟩,⟨⟨Z711,(R Z5042 u76 76),Z711,Z711⟩,⟨(R Z1892 u38 38),Z5995,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2900 88),(R Z6989 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3727,Z7626,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4270 u22 22) u86 86),Z7754,Z88⟩,⟨(R u88 Z1156 88),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,Z6683,Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R Z7133 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z291,(R Z4750 u76 76),Z291,Z291⟩,⟨Z1413,Z5707,Z1413,Z1413⟩,⟨(R u49 Z2521 49),Z6808,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3294 127),(R Z7239 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5795 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6898 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z7366 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5087 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1919,Z6079,Z1919,Z1919⟩,⟨(R u113 Z2955 113),Z7015,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,Z7647,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4336 u38 38),Z7790,(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5396 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2245,(R Z6727 u110 110),Z2245,Z2245⟩,⟨Z3199,(R Z7163 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,Z5726,Z1478,Z1478⟩,⟨(R u113 Z2540 113),Z6828,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R (R Z7261 u82 82) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z591,(R Z4986 u76 76),Z591,Z591⟩,⟨Z1757,(R Z5821 u106 106),Z1757,Z1757⟩,⟨Z2793,(R Z6916 u82 82),Z2793,Z2793⟩,⟨Z3639,Z7424,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5150 u36 36) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R Z6175 u82 82),Z2016,Z2016⟩,⟨(R u90 Z3004 90),(R Z7040 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3842,Z7666,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,Z7696,(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R (R Z5324 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),Z6487,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3075,Z7067,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z201 1),(R Z4568 u36 36),(R Z7840 u116 116),(R u1 Z201 1)⟩,⟨(R u90 Z1326 90),(R Z5601 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2341,(R Z6751 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3234 63),(R Z7187 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4861 u36 36) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1529,(R (R (R Z5754 u36 36) u38 38) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2610 49),Z6855,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z7291 u82 82) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z688,(R (R Z5023 u38 38) u76 76),Z688,Z688⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨(R u127 Z2850 127),Z6973,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R Z7575 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4125 u22 22) u86 86),(R (R Z7727 u110 110) u116 116),(R u1 Z41 1)⟩,⟨Z1063,(R (R (R Z5363 u22 22) u36 36) u86 86),Z1063,Z1063⟩,⟨Z2149,Z6607,Z2149,Z2149⟩,⟨Z3116,Z7117,Z3116,Z3116⟩⟩,⟨⟨(R Z268 u22 22),Z4676,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1381,Z5640,Z1381,Z1381⟩,⟨(R u112 Z2499 112),(R Z6776 u116 116),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3261 127),(R Z7225 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z466,Z4897,Z466,Z466⟩,⟨Z1606,(R Z5774 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2705 49),(R Z6879 u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3506,(R Z7349 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5073 u22 22) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1897,(R Z6013 u110 110),Z1897,Z1897⟩,⟨(R u49 Z2917 49),Z6995,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3735,Z7632,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4278 u22 22) u38 38) u86 86),Z7758,(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,(R Z6699 u110 110),Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z7139,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4757,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5711 u36 36),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2526 113),(R Z6815 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7244 u82 82) u110 110),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5800 u38 38) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R Z6902 u82 82),Z2753,Z2753⟩,⟨Z3602,Z7387,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z748 79),(R Z5131 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1956,Z6093,Z1956,Z1956⟩,⟨Z2965,Z7026,Z2965,Z2965⟩,⟨Z3799,Z7651,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z152,(R Z4444 u106 106),(R Z7794 u116 116),Z152⟩,⟨(R Z1260 u26 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6731 u82 82),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3203,(R (R Z7167 u110 110) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4797 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,Z5731,Z1482,Z1482⟩,⟨(R u49 Z2544 49),Z6833,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R (R Z7268 u82 82) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z632 15),(R Z5001 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1762 u106 106),Z5826,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2802 u86 86),Z6923,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3645,Z7434,Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5157 u38 38),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6211 u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3018,(R Z7044 u82 82),Z3018,Z3018⟩,⟨Z3849,Z7676,Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34172 ok34172)
