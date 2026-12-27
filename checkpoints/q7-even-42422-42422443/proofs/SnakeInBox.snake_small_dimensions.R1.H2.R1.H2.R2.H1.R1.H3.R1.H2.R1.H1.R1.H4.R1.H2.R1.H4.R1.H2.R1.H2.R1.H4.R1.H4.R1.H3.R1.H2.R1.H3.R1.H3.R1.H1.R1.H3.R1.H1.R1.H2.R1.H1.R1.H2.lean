import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s41362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8117396136133673811988) (lf 57349)) (node (lf 2214830097) (lf 1116998268757737496) (lf 2214830097) (lf 2214830097)) (node (lf 127007083520135) (lf 105015708942344) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361844068098150) (lf 1004413780731969604) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 11476885643) (lf 3309929) (lf 7969840206738331500580) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1116992771199516716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644899552838074382) (lf 122604942589964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528306159701) (lf 134155384815720) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161207443) (lf 1335340) (lf 8117540263416377835562) (lf 14161207443)) (node (lf 135802102669463) (lf 119858981978166) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 945846088077295652) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 990899676335603720) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 819734300642869264) (lf 7969939299124273365052) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 1135019264605585484) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053652125) (lf 1004411580500721714) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249018097) (lf 7748461250260765179916) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8117459186528457113620) (lf 7158066364012550996100)) (node (lf 1400995) (lf 136347495596056) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 118753631862792) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175161549) (lf 945864779774967878) (lf 16175161549) (lf 16175161549))) (node (node (lf 112709673787531) (lf 3506553) (lf 9002956954059747770404) (lf 112709673787531)) (node (lf 1974417) (lf 1638444) (lf 1974417) (lf 1974417)) (node (lf 1513271052682756112) (lf 846758098034458644) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8121147447) (lf 846758097832804360) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 9002902918560800620594) (lf 85771907383428)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 1004400584578973734) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599005) (lf 6936642381429482881036) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572230805) (lf 109960827142160) (lf 9002956971651933814852) (lf 121506572230805)) (node (lf 1564859) (lf 138552290541646) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 1004406083345154104) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 7969903243938975268876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 6789149506826970382372) (lf 13221666949)) (node (lf 127005875298439) (lf 102265050841116) (lf 127005875298439) (lf 127005875298439)) (node (lf 129206509461643) (lf 1004392886252634124) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 3539327) (lf 846767996390572070) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 16107044908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 981902380672499858) (lf 972858889748545556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077785) (lf 972867685371379720) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642887) (lf 13826023502) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 1098969576328912934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 7748371178268217606156) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 131951059927056) (lf 990910672257384536) (lf 8117414157133615939732)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1004423675531460664) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 7453223277486374420500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9739988966106397196292) (lf 3227993) (lf 7305712384087305895972) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 112160655638556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 891817738975625228) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 13086588952) (lf 9002812842170206535722) (lf 9346855575561)) (node (lf 7852204053) (lf 138550143057966) (lf 7852204053) (lf 7852204053)) (node (lf 51133264076821) (lf 860285396368900132) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284664) (lf 97863514603528) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 864770297587499024) (lf 8117540271112959230008) (lf 1269787)) (node (lf 68723839311931) (lf 136352864600148) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 1004418177033715754) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 7969759128750899150860) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 5637505048) (lf 1319063) (lf 1319063)) (node (lf 125907840311429) (lf 120959097626716) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1004418178241675324) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 6936741465019331723284) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7305757411287486660628) (lf 286739)) (node (lf 4362346513) (lf 136352864600088) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 122608163454984) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266891) (lf 1004421477313478724) (lf 8255266891) (lf 8255266891))) (node (node (lf 1155085) (lf 3457393) (lf 7453367401470543560740) (lf 1155085)) (node (lf 11745419407) (lf 12482723884) (lf 11745419407) (lf 11745419407)) (node (lf 131405532684431) (lf 860277698713649172) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566549) (lf 801717702841434120) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 136350381572140) (lf 6936804531906789441586) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 864793388674187322) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1004421475165995044) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846119099) (lf 1098989367538040840) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 9664036880) (lf 972880880585080892) (lf 51129505521677)) (node (lf 139101174472861) (lf 136353133035596) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763637916) (lf 945860937054306354) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 9002839847275296391180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 9002920916466635718676) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 16107044888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918146) (lf 122610311200776) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980517069) (lf 1004423676470984774) (lf 16980517069) (lf 16980517069))) (node (node (lf 112710479126669) (lf 3375485) (lf 9003001990056021557284) (lf 112710479126669)) (node (lf 3959873587) (lf 963882476215304236) (lf 3959873587) (lf 3959873587)) (node (lf 50033618231379) (lf 882810540257738772) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 945837291111350280) (lf 16712130791) (lf 16712130791))) (node (node (lf 10470203524) (lf 117661167280214) (lf 8117540267814424346674) (lf 10470203524)) (node (lf 66524816023577) (lf 109964048367680) (lf 66524816023577) (lf 66524816023577)) (node (lf 1549304248486510616) (lf 882796792805621798) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17249050845) (lf 7969660049559096819724) (lf 17249050845) (lf 17249050845))) (node (node (lf 88521223348365) (lf 7600977371862391160848) (lf 990899677141106756) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 16107044948) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876579) (lf 891817741928415288) (lf 876579) (lf 876579)) (node (lf 3244301) (lf 8117513225325939146764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 6567806592340562624548) (lf 1006706695)) (node (lf 1515687) (lf 864776895999770652) (lf 1515687) (lf 1515687)) (node (lf 8634058123378647646346) (lf 765688908842614796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 1098989372571549770) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 89619861700624) (lf 9002893904764476096550) (lf 5301985295)) (node (lf 7852204083) (lf 100067235512366) (lf 7852204083) (lf 7852204083)) (node (lf 51133264076883) (lf 1004423673115541524) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943320) (lf 801731996492808200) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48929945346069) (lf 14362632278) (lf 8117450199120411656248) (lf 48929945346069)) (node (lf 102816351084699) (lf 138551351017536) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 1004403883382341674) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 9002749775282748817420) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 85764859985944) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 105013293342740) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1098979471933562936) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 738671709728833556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188963496839159812) (lf 3178845) (lf 9002812838871671652388) (lf 1188963496839159812)) (node (lf 1053937981793255562) (lf 1134992876326518812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832738507) (lf 909804096918732812) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 122610042863704) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 864780749122306076) (lf 828755796904312874) (lf 9731956877)) (node (lf 7852040213) (lf 105565330604086) (lf 7852040213) (lf 7852040213)) (node (lf 64327672045637) (lf 860290893927120932) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410180837560) (lf 909828284765110280) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6107144219) (lf 9663873040) (lf 9003002001051137835064) (lf 6107144219)) (node (lf 33539064438813) (lf 14631370842) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556749) (lf 105014769811498) (lf 68725718556749) (lf 68725718556749)) (node (lf 1827007) (lf 6789203536828359393292) (lf 1827007) (lf 1827007))) (node (node (lf 1269911) (lf 11677319192) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 122604941836296) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 990896933999181884) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 6936777493816350752788) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8117414150532183326740) (lf 1204357)) (node (lf 105563922071696) (lf 1080976068271767576) (lf 105563922071696) (lf 105563922071696)) (node (lf 119310502125765) (lf 108864469516296) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925323) (lf 107759119622212) (lf 1925323) (lf 1925323))) (node (node (lf 42334217707533) (lf 3178869) (lf 9002893903664964468772) (lf 42334217707533)) (node (lf 131403384971407) (lf 918839882200645676) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 1004393986301149204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 972854491231649800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496389) (lf 837769590745808950) (lf 7231970451485188653106) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 13423296570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 105014367158308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558109) (lf 990910671452045320) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569869) (lf 9150404794865009737744) (lf 1098981670956892220) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 963883575726997582) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 990896933328093234) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 846753702739410956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 9002956945263654748180) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 109961632120860) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385788735498) (lf 134153237331976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957100675276) (lf 1098987173548294214) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918813498284261508) (lf 3473789) (lf 6936741474914936373286) (lf 918813498284261508)) (node (lf 102816619585683) (lf 1117004865827602476) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222141603906) (lf 1004411578487455764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 1098959680723648520) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 1638467) (lf 7231970454783723536440) (lf 5838675991)) (node (lf 16711688377) (lf 918839882737614912) (lf 16711688377) (lf 16711688377)) (node (lf 136354006221000) (lf 1004413778718703654) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980549821) (lf 6125057699778824273932) (lf 16980549821) (lf 16980549821))) (node (node (lf 121506840682637) (lf 112159850332176) (lf 8117540281008563880010) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 131955757547606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 1004413779926663224) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 9003001976861882023948) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 7748398213060121411620) (lf 4765048839)) (node (lf 32438747504683) (lf 918844285615964188) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755211) (lf 860288693293219852) (lf 6241755211) (lf 6241755211)) (node (lf 16040714415) (lf 1004421478253002834) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 981874338628845584) (lf 9002956955159259398182) (lf 13892722831)) (node (lf 3422855189) (lf 109962840408110) (lf 3422855189) (lf 3422855189)) (node (lf 51132995625029) (lf 1098983322371915796) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 801734195516096520) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945329673) (lf 16107462768) (lf 8117459206319666413624) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 1117004871196672076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 882798991828877354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 6936723446222775697420) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 927827290380009496) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 105015306608690) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1004410481660166204) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 6936723450620822208532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885902347) (lf 3514795) (lf 7453313358275015016484) (lf 2885902347)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 972882532268441612) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 120959097700444) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 100060054863916) (lf 8117414162626811232298) (lf 3422724115)) (node (lf 31339772796967) (lf 1117002670965456950) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 1004410480049553444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389615675) (lf 1098979471933243400) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 7084252365015470014480) (lf 8117450201319434911804) (lf 10537361547)) (node (lf 4362575901) (lf 1117024662405972080) (lf 4362575901) (lf 4362575901)) (node (lf 12839492372788973043788) (lf 860288695843356722) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658067569) (lf 7969795157547918180364) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 12214255640) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 105014366601224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 122608163815484) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 801722104512135188) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 7969876226739257507860) (lf 1335431)) (node (lf 352291) (lf 13825064984) (lf 352291) (lf 352291)) (node (lf 118760746303684) (lf 111057050353672) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250187) (lf 1099000917779185732) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 8117477209723059650596) (lf 81000834017453136398098442)) (node (lf 1974447) (lf 1116998268757737516) (lf 1974447) (lf 1974447)) (node (lf 7583948817) (lf 1004400583371014164) (lf 7583948817) (lf 7583948817)) (node (lf 138554908754148) (lf 738671705165299720) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5704458261) (lf 1135007172595253302) (lf 846774593460338738) (lf 5704458261)) (node (lf 3825655833) (lf 9150503897146556252218) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 1098968476817285156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619388) (lf 6051198665889813790732) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663780156267462668) (lf 105562780467216) (lf 8117477227315245695044) (lf 85837127663780156267462668)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 1098983324385181746) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 7969876222341210996748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 990873288862040084) (lf 10000375941)) (node (lf 11745419399) (lf 1116978477548273692) (lf 11745419399) (lf 11745419399)) (node (lf 129207314784459) (lf 666609717040283660) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3408255) (lf 7969822193439333613606) (lf 1171471)) (node (lf 837769598262853778) (lf 136347495596076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020456222074355730) (lf 945860935041040404) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 828752495148040200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 13691543628) (lf 7969840217733447778360) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 113262583201856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278171) (lf 1004421475300212774) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 6936714439023520940044) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 113259361976336) (lf 9002984000946279481426) (lf 121508719730837)) (node (lf 17248559293) (lf 136354072559706) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 972882535221231672) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 6789140490831622602772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 9002776810074652622884) (lf 13355901063)) (node (lf 58826892337163) (lf 7600977378459460927516) (lf 58826892337163) (lf 58826892337163)) (node (lf 51132458688525) (lf 1004406080392364044) (lf 51132458688525) (lf 51132458688525)) (node (lf 8657969257) (lf 115455701016658) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892706439) (lf 1080953530431176720) (lf 6936777505910978658346) (lf 13892706439)) (node (lf 4094107669) (lf 113261375242286) (lf 4094107669) (lf 4094107669)) (node (lf 46734814781461) (lf 1004393987374891044) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 828760191729549320) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107210772) (lf 79167790186512) (lf 9002920936257845018680) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 117661166649428) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 909832139498405930) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 6789167508031340363788) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 100059182366744) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 107764958093380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876133) (lf 909830485197799484) (lf 1876133) (lf 1876133)) (node (lf 3326245) (lf 8117315071340380995604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476770955) (lf 3309923) (lf 828752498369429540) (lf 11476770955)) (node (lf 1351112876580225036) (lf 11677319212) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1695823) (lf 990868890211549196) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1098999263142862940) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 112155286855724) (lf 9002893906963499352106) (lf 10403094675)) (node (lf 101717107957927) (lf 113261912113206) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 909832139095752740) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 990895278289027080) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 7895909104260166680592) (lf 7969903270327254335548) (lf 14698111123)) (node (lf 68723839311901) (lf 963882476215369804) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788570325020) (lf 882810542271004722) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 8657969217) (lf 6936804511016068513804) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 109964048203800) (lf 1826959) (lf 1826959)) (node (lf 127007486189767) (lf 105014769303560) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 891820484734795844) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 7305739396888977145876) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 828743702276407316) (lf 90117)) (node (lf 4362346525) (lf 112163608428568) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 122607894986760) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098148) (lf 945863680263340100) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624369291) (lf 3342697) (lf 8117414159328276348964) (lf 13624369291)) (node (lf 11745452199) (lf 864793387331960876) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 1098983321835044876) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 666609712007053320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 548908) (lf 990885383489945642) (lf 12013756563)) (node (lf 100617327796375) (lf 138550679928886) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1004418176631062564) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 1098986069003108360) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 837748699420786704) (lf 945859282820808764) (lf 1286173)) (node (lf 106115557187741) (lf 117661435084876) (lf 106115557187741) (lf 106115557187741)) (node (lf 138553297944780) (lf 909832140035276850) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249018049) (lf 7969822179145682452492) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3342661) (lf 9002902902068126203924) (lf 1089541)) (node (lf 1466531) (lf 14362001432) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 122610042732552) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980467917) (lf 1004418178912763974) (lf 16980467917) (lf 16980467917))) (node (node (lf 112710479093899) (lf 3539321) (lf 8117540260117842952228) (lf 112710479093899)) (node (lf 16174817425) (lf 136352864600108) (lf 16174817425) (lf 16174817425)) (node (lf 184725470298128) (lf 860290892853379092) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986896951) (lf 882786895388639240) (lf 7986896951) (lf 7986896951))) (node (node (lf 10470203538) (lf 12886237248) (lf 9002920932959310135346) (lf 10470203538)) (node (lf 4362543129) (lf 136351925076026) (lf 4362543129) (lf 4362543129)) (node (lf 66526426865689) (lf 1004403883113906214) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980598973) (lf 7231790286609372577804) (lf 16980598973) (lf 16980598973))) (node (node (lf 103914386186381) (lf 981894679593959440) (lf 8117540277710028996676) (lf 103914386186381)) (node (lf 1564855) (lf 14362001492) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 882810542673657912) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 6936723459416915230756) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 747674510333100044) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 111063493050442) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 10939293740) (lf 9002857875967457067046) (lf 5301723147)) (node (lf 4094107699) (lf 16643981356) (lf 4094107699) (lf 4094107699)) (node (lf 1089988771729391762) (lf 1004421474092253204) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 990882084149297160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 688163) (lf 7453367412465659838520) (lf 14429905047)) (node (lf 138001394393267) (lf 119859653066816) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 1099000915765919782) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 7969732107153134878732) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939724) (lf 136349106503696) (lf 9003002018643323879512) (lf 8117414157133615939724)) (node (lf 581699) (lf 9298276037806919712880) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 105015709335608) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7748371182666264117268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 7969795170742057713700) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 113260167282716) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 891789698409218060) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 990910671653404760) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 1335320) (lf 6936804527508742930474) (lf 18143082815497)) (node (lf 4093943829) (lf 9150422830154240180278) (lf 4093943829) (lf 4093943829)) (node (lf 64327403610181) (lf 1004400584444756004) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812229816) (lf 1098976173398310920) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1946378259) (lf 109960826650640) (lf 972878681561825336) (lf 1946378259)) (node (lf 4094124077) (lf 138551887888468) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605901) (lf 972870984376451114) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 8117333081340843999244) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 360472) (lf 1319055) (lf 1319055)) (node (lf 1026932878649893058) (lf 14966128703) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 972882535489667132) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 765693307493105684) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7453331363877431509012) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 112155823800344) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 107764957872136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 990899676537126980) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957888523) (lf 3482023) (lf 7748515306650433257508) (lf 24740957888523)) (node (lf 16040452263) (lf 1116994970222805036) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 738671709124853780) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 828739301008310280) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 136352529055788) (lf 7969822200036403380274) (lf 1220629)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 990896932388569124) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 972892974139195400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 1116971880478507024) (lf 9002983988851651575868) (lf 33537050976269)) (node (lf 105565801365660) (lf 138552156323916) (lf 105565801365660) (lf 105565801365660)) (node (lf 138553297830044) (lf 1004418177570586674) (lf 138553297830044) (lf 138553297830044)) (node (lf 3187075) (lf 7231970430594467725324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 7969939277134040809492) (lf 4630585349)) (node (lf 125355399856260) (lf 16643981336) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 12818645000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980418765) (lf 108864469794886) (lf 16980418765) (lf 16980418765))) (node (node (lf 112710479093893) (lf 3391869) (lf 1098968476817358884) (lf 112710479093893)) (node (lf 3691405331) (lf 981896874993221676) (lf 3691405331) (lf 3691405331)) (node (lf 63227757764691) (lf 882786897200971796) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 972858889278226440) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910035) (lf 117661167542358) (lf 9002983983354093436978) (lf 1677910035)) (node (lf 12953526455) (lf 13423345728) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 1004410480183771174) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050813) (lf 8117234002149041668108) (lf 17249050813) (lf 17249050813))) (node (node (lf 103914654638229) (lf 918813494458548240) (lf 9003002007648207601732) (lf 103914654638229)) (node (lf 11806492703664705601592) (lf 16643981396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 891813887665029176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 9002956940865608237068) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3195219) (lf 6789167521225479897124) (lf 1543577607)) (node (lf 1515685) (lf 105563585773596) (lf 1515685) (lf 1515685)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1098989367538212938) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 7969885243834116915238) (lf 9731956875)) (node (lf 4094058533) (lf 837765193840148526) (lf 4094058533) (lf 4094058533)) (node (lf 48933972369477) (lf 105013293416468) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943288) (lf 828753594659684360) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143619751945) (lf 14362894422) (lf 882806689014251576) (lf 18143619751945)) (node (lf 138001260109995) (lf 112163608494156) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 860290894329774122) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 6272640659568023879692) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 864776894657298456) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 122606552866852) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1099000916973879352) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 9002749779680795328532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1138699) (lf 3244381) (lf 6936804524210208047140) (lf 1138699)) (node (lf 1053944578863022218) (lf 117658213859356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849485) (lf 1004413776973873164) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 1098997069152944216) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715085) (lf 10940022812) (lf 9002839863767970807850) (lf 10805715085)) (node (lf 11363464596172407341076) (lf 9150449851752004452406) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51132995510293) (lf 1004406082002976804) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 972878680487821320) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 1080943082922508304) (lf 7453367414664683094076) (lf 3959644179)) (node (lf 68723570860077) (lf 16107765872) (lf 68723570860077) (lf 68723570860077)) (node (lf 51132995575837) (lf 122606955855914) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445859000902036996286) (lf 6936777489418304241676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 837769590141796376) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 105013292728328) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 990895278490615868) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 7231925398996240449556) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 846758100785922068) (lf 1335429)) (node (lf 1335331) (lf 1117004865827602456) (lf 1335331) (lf 1335331)) (node (lf 118760746303684) (lf 108858027065352) (lf 118760746303684) (lf 118760746303684)) (node (lf 1925291) (lf 122608700686404) (lf 1925291) (lf 1925291))) (node (node (lf 42334217805837) (lf 3195253) (lf 7969885242734605287460) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 105558753935404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 765693306889125908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 990868890009567240) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946361877) (lf 864791194952532022) (lf 7453331380370105925682) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 1135017069743407162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 90166933577764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889361469) (lf 1098997064119549960) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 85835946946058649289785356) (lf 9297978747454954586128) (lf 7453376426261984362564) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 981897974504915022) (lf 138551150198940) (lf 138551150198940)) (node (lf 778319) (lf 1004423675128807474) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 9002857861673805905932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 8117540251321749930004) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 918820090991181852) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 134148203995144) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573144268) (lf 1098987168514957382) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 918820095555379338) (lf 3539325) (lf 6936777503711955402790) (lf 918820095555379338)) (node (lf 133603213631667) (lf 13825065004) (lf 133603213631667) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 909832138022010900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 747687700647411720) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 1638595) (lf 7305757431078695960632) (lf 3691175955)) (node (lf 136352328261814) (lf 112163071557696) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776136) (lf 945847187588923430) (lf 16644776136) (lf 16644776136)) (node (lf 139104664395965) (lf 6272631652368769122316) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 927820693713305616) (lf 9002983996548232970314) (lf 121508719763613)) (node (lf 12953559225) (lf 136353804124246) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 1098955282677825548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 7969759141945038684196) (lf 11208351879)) (node (lf 25841543503883) (lf 109961632448540) (lf 25841543503883) (lf 25841543503883)) (node (lf 5167996941) (lf 1004403881369075724) (lf 5167996941) (lf 5167996941)) (node (lf 8855513644349823500462) (lf 990907379560972370) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 9663963152) (lf 8117540261217354580006) (lf 11745222795)) (node (lf 7852154917) (lf 13423198254) (lf 7852154917) (lf 7852154917)) (node (lf 64327672045651) (lf 1098959680724262932) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 828755793682972680) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48932092846101) (lf 16644333688) (lf 9002902921859335503928) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 1135019269706186828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 1004410480452206634) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 7969741114352389636108) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 85767544340504) (lf 221199) (lf 221199)) (node (lf 11953940565911115702338) (lf 105015709261880) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6778560549) (lf 891817742196850748) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033517067) (lf 3162467) (lf 7748461263454904713252) (lf 5033517067)) (node (lf 33538124898317) (lf 138548935098396) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758931085) (lf 972854491702034444) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 120953259155548) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 102265520603180) (lf 846770195413827626) (lf 5570207763)) (node (lf 30239992635415) (lf 7896125297933001785398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 891817740586237988) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 882808885621522440) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 900805697044971536) (lf 882808888037507132) (lf 12550643867)) (node (lf 8389140541) (lf 1135043458961997944) (lf 8389140541) (lf 8389140541)) (node (lf 12839352759550854397980) (lf 1004403883919212594) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658067521) (lf 8117369110137863028748) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 1116992771199516696) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 90166329114632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1098983325056270396) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 9002812830075578630164) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 8117450179329202356244) (lf 1204363)) (node (lf 417827) (lf 1135020364117164056) (lf 417827) (lf 417827)) (node (lf 14497161414) (lf 122609103093768) (lf 14497161414) (lf 14497161414)) (node (lf 16846250155) (lf 909835982755938374) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 3408249) (lf 909817291662245924) (lf 81000834017453136196747268)) (node (lf 16174669969) (lf 1135012667535654956) (lf 16174669969) (lf 16174669969)) (node (lf 7583932433) (lf 860288693830090772) (lf 7583932433) (lf 7583932433)) (node (lf 138555110105316) (lf 765693303332175880) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5704491029) (lf 864793393975787578) (lf 9002857882564526833714) (lf 5704491029)) (node (lf 8120639543) (lf 113262180548666) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1099000915631702052) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 6124985642184786214924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 9150449830861283524624) (lf 7969939303522319876164) (lf 85837127663781805736230924)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1098976173398679602) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 8117450174931155845132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 9003001981259928535060) (lf 11074117765)) (node (lf 15503581351) (lf 100066027552796) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221707) (lf 1004384090159480844) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 972888576562495562) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 3441023) (lf 7231970444888118886438) (lf 1140973579)) (node (lf 1089973376620322978) (lf 138546787287084) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133605361377491) (lf 945837291984273428) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 846766893925957640) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 13690830915) (lf 8117414170323392626744) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 12885590080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 1004423674323501094) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 7231862344203410636812) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 9664364560) (lf 990907373722501202) (lf 121508719730829)) (node (lf 12953526433) (lf 138553095848026) (lf 12953526433) (lf 12953526433)) (node (lf 1892515) (lf 972878680957845560) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 6936714443421567451156) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 6789203550022498926628) (lf 13356032135)) (node (lf 58827831894059) (lf 918820091528314908) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755205) (lf 882810539720867852) (lf 6241755205) (lf 6241755205)) (node (lf 1657395039200723048) (lf 122609640210514) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 1116982327450206224) (lf 7231925411090868355114) (lf 13892968591)) (node (lf 7852236857) (lf 981880382318870574) (lf 7852236857) (lf 7852236857)) (node (lf 64327135158293) (lf 860280998322323492) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641107641) (lf 846774590507466760) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252196339615170568) (lf 783705503086870544) (lf 7969939296925250109496) (lf 84628054252196339615170568)) (node (lf 4362575931) (lf 119860189937748) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 909820589593149482) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 6936741460621285212172) (lf 2056415) (lf 2056415))) (node (node (lf 516111) (lf 105557411594264) (lf 516111) (lf 516111)) (node (lf 97926681115943859833552900) (lf 122608834625599) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1004413780195098684) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 9002758786880050085908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624254603) (lf 3342691) (lf 9002839860469435924516) (lf 13624254603)) (node (lf 1351112876580175884) (lf 837769590141796396) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 5302214727) (lf 1004423672578670604) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 1099000919389798492) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 10939433004) (lf 7969885246033140170794) (lf 12013707411)) (node (lf 101717107957911) (lf 12214501430) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 909817291058266148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 103361072824328) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 8043483056850111528976) (lf 8117477222917199183932) (lf 12550627467)) (node (lf 4094009373) (lf 981896874993287244) (lf 4094009373) (lf 4094009373)) (node (lf 139103053766861) (lf 882803389875388466) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050873) (lf 7231952416195958210572) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 918839882200645656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 122606955347976) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 1004411581708681284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 7453313349478921994260) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 9002839851673342902292) (lf 90119)) (node (lf 2214797329) (lf 13422460952) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 105015977410568) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1004418178778546244) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3285391) (lf 846766896878944292) (lf 13624500363)) (node (lf 11745452175) (lf 918836583665713196) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 1098955282677751820) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 738667307118723080) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 1597484) (lf 9003001993354556440618) (lf 14161240211)) (node (lf 135801968418983) (lf 900825491073138746) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 972882533879054372) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 1098987168514752520) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069845) (lf 864770297587662864) (lf 9002956967253887303740) (lf 51129237069845)) (node (lf 139101174472891) (lf 119860458373196) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510666272924) (lf 909824987639660594) (lf 121510666272924) (lf 121510666272924)) (node (lf 17248952513) (lf 8117396131735627300876) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8117477200926966628372) (lf 872488965)) (node (lf 1351717) (lf 14630469656) (lf 1351717) (lf 1351717)) (node (lf 50033081278475) (lf 120959097602056) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517093) (lf 1004421477447696454) (lf 16980517093) (lf 16980517093))) (node (node (lf 86321394720901) (lf 3187075) (lf 972867686445547556) (lf 86321394720901)) (node (lf 131954281660560) (lf 138551887888428) (lf 131954281660560) (lf 131954281660560)) (node (lf 184725470281744) (lf 846758100181942292) (lf 184725470281744) (lf 184725470281744)) (node (lf 7986667575) (lf 891794094777597960) (lf 7986667575) (lf 7986667575))) (node (node (lf 10000416900) (lf 1135012670153392192) (lf 8117513246216660074546) (lf 10000416900)) (node (lf 8120705081) (lf 138550948364346) (lf 8120705081) (lf 8120705081)) (node (lf 1549304248486510676) (lf 860290894061338662) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17249050869) (lf 7453151215494289850380) (lf 17249050869) (lf 17249050869))) (node (node (lf 121506572230797) (lf 13422952464) (lf 972885278631592004) (lf 121506572230797)) (node (lf 1564847) (lf 14630469716) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 882806688410271800) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 9002920912068589207564) (lf 3326217) (lf 3326217)))) (node (node (node (lf 882795696851353733) (lf 3260753) (lf 7453232293481722200100) (lf 882795696851353733)) (node (lf 1368229) (lf 900825489059872796) (lf 1368229) (lf 1368229)) (node (lf 8043708269824413548682) (lf 1004393985764278284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 111057654505546) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239495) (lf 1335363) (lf 7748515307749944885286) (lf 3154239495)) (node (lf 3825623077) (lf 16912449580) (lf 3825623077) (lf 3825623077)) (node (lf 1089990970752647314) (lf 990896931314827284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305946681) (lf 90166933094408) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 963870385950048390) (lf 1335380) (lf 7748515317645549535288) (lf 963870385950048390)) (node (lf 103916399583387) (lf 131954281152576) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 860285396771553322) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 8117306059743079727116) (lf 974959) (lf 974959))) (node (node (lf 8117414155484147122316) (lf 138548129792016) (lf 1098997064119681112) (lf 8117414155484147122316)) (node (lf 614467) (lf 105012756471820) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 122607895380024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7969732111551181389844) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496369373188) (lf 3293529) (lf 8117369123332002562084) (lf 1188963496369373188)) (node (lf 837765199679471754) (lf 981870486714220572) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980293) (lf 1004411577950584844) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 1004423677678944344) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140957193) (lf 89620667007004) (lf 7231952432688632627242) (lf 1140957193)) (node (lf 7852236837) (lf 900825490804703286) (lf 7852236837) (lf 7852236837)) (node (lf 48933972254741) (lf 860288694903832612) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 846777889042399240) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1946378251) (lf 79170474541072) (lf 9002983986652628320312) (lf 1946378251)) (node (lf 4094124061) (lf 981902379933450326) (lf 4094124061) (lf 4094124061)) (node (lf 51133398229021) (lf 990885382885965866) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 765688909446594572) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 136347495268376) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 105012755791880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 972880879981101116) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 9002776801278559600660) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 7748479269057321205780) (lf 1106053)) (node (lf 12953329821) (lf 963882476215304216) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 107758515421192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 1004423676336767044) (lf 1958123) (lf 1958123))) (node (node (lf 24740957921293) (lf 3506545) (lf 8117450188125295378468) (lf 24740957921293)) (node (lf 16040452239) (lf 1135009369000722476) (lf 16040452239) (lf 16040452239)) (node (lf 999912930287337614) (lf 1004392886789505044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 846753699786227720) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677893651) (lf 138549404860460) (lf 8117396152626348228658) (lf 1677893651)) (node (lf 9076653869361651925158) (lf 9150449853951027707962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 990882084351082532) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 990907372917112840) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 7084369458605781860368) (lf 990895279094595644) (lf 51129237020685)) (node (lf 138551351550138) (lf 9150666036628746534988) (lf 138551351550138) (lf 138551351550138)) (node (lf 1826911) (lf 972882534818578482) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7969840193544191967244) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 1368103) (lf 16912449560) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 6980100104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063198040268) (lf 108858631249990) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 702640716170477700) (lf 3416479) (lf 6567806593440074252326) (lf 702640716170477700)) (node (lf 3959840787) (lf 13690830892) (lf 3959840787) (lf 3959840787)) (node (lf 63228026216531) (lf 1004410478975811604) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 990873288056143880) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 1638435) (lf 9003001997752602951730) (lf 1677910023)) (node (lf 136902151184567) (lf 1117002671636545600) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564376776) (lf 891803992060379174) (lf 14564376776) (lf 14564376776)) (node (lf 141304224522429) (lf 666609717644263436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682645) (lf 7896125277042280857616) (lf 1098986069003403332) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 16912449620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 8117540246923703418892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 6936741473815424745508) (lf 2617319431)) (node (lf 12349391012) (lf 9150449837458353291292) (lf 12349391012) (lf 12349391012)) (node (lf 1679437) (lf 801717705861644300) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 8117477210822571278374) (lf 9731956871)) (node (lf 4094058517) (lf 105564793733166) (lf 4094058517) (lf 4094058517)) (node (lf 64327403610195) (lf 81370840555540) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 846767993437601800) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48930482233365) (lf 14631067738) (lf 9002893914660080746552) (lf 48930482233365)) (node (lf 138001260109979) (lf 963882483865796684) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 1004406082405629994) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 6567788564747913576460) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 109961631989784) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 122606687084582) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 882810542942093372) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 6272640663966070390804) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885787659) (lf 3277149) (lf 7231952429390097743908) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 119857237147676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 945832893937762316) (lf 13758980237) (lf 13758980237)) (node (lf 16846332147) (lf 1098997064119607384) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170764) (lf 1134996726765027356) (lf 7231970447087142141994) (lf 87970662170764)) (node (lf 11363716799950966112276) (lf 109963377279030) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327672045589) (lf 882810541331480612) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 990893079265738760) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 1116971880478343184) (lf 7748515319844572790844) (lf 6107389979)) (node (lf 68723570860061) (lf 16644636792) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1098983323848310826) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 7231925394598193938444) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 864791188308672536) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 81370235961352) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 1004423675799896124) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 7305712375291212873748) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 9002857866071852417044) (lf 1138823)) (node (lf 303139) (lf 1135019264605519896) (lf 303139) (lf 303139)) (node (lf 118760746303684) (lf 122608834625544) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 1098986074036666436) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 9002902910864219226148) (lf 81000833945388945089052676)) (node (lf 1581231) (lf 963875879145439276) (lf 1581231) (lf 1581231)) (node (lf 7583948877) (lf 1004396185324437524) (lf 7583948877) (lf 7583948877)) (node (lf 138555110105330) (lf 76972793364488) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46731190542357) (lf 981884785264377910) (lf 7969840214434912895026) (lf 46731190542357)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 122606553202724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 1098999263142838280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 102264245534736) (lf 7969885260326791331908) (lf 85837127663781805736280084)) (node (lf 138551351550108) (lf 13825114190) (lf 138551351550108) (lf 138551351550108)) (node (lf 1827035) (lf 105015306682418) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7453367388276404027404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 972858890352525332) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 85767544471580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 134155384815624) (lf 129206509478091) (lf 129206509478091)) (node (lf 138554170441932) (lf 1099000917913403462) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 918820095354028164) (lf 3359103) (lf 9002812839971183280166) (lf 918820095354028164)) (node (lf 133602945163411) (lf 119852807913516) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438002440724053245970) (lf 909808494965243924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 765702099425329160) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 112155823800355) (lf 7453331383668640809016) (lf 5838659603)) (node (lf 1531963) (lf 9150503900445091135552) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 6567779557548658819084) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386137229) (lf 7896134284241535614992) (lf 1098989367538286666) (lf 103914386137229)) (node (lf 141300197728441) (lf 138552827412566) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 945857083193573432) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 6272631656766815633428) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 8117333094534983532580) (lf 13355835527)) (node (lf 58827026571307) (lf 981894680399265820) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458688581) (lf 860290892316508172) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 990907373118521426) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 10939924496) (lf 972868785957175334) (lf 13892706443)) (node (lf 7852154901) (lf 112161863598126) (lf 7852154901) (lf 7852154901)) (node (lf 51132995624981) (lf 1099000914557960212) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 846770192460890120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31338296188937) (lf 16912769148) (lf 7969903268128231079992) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 963883583377424462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 891817740988891178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 9002758782482003574796) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 981870486713761816) (lf 778267) (lf 778267)) (node (lf 11953868503918561476612) (lf 105015977697340) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2007269) (lf 891816086688284732) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 7453232284685629177876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597722763) (lf 3195235) (lf 7969822192339821985828) (lf 9597722763)) (node (lf 33538124849165) (lf 837765192095219756) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738445) (lf 1004421473555382284) (lf 14832738445) (lf 14832738445)) (node (lf 16577880243) (lf 122610311299164) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 102259078152236) (lf 9002857878166480322602) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 891802892548751396) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266875) (lf 909830483788398600) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698127515) (lf 7600761199080276983824) (lf 9002893916859104002108) (lf 14698127515)) (node (lf 35738221912093) (lf 927853679062138956) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492372788972978204) (lf 860290894866645042) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658034801) (lf 801717706465624076) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 102260219002904) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 122606552645640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1098981670956818492) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 6936804515414115024916) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 882786897804951572) (lf 1335435)) (node (lf 1351843) (lf 119852807913496) (lf 1351843) (lf 1351843)) (node (lf 14497161412) (lf 115455096930312) (lf 14497161412) (lf 14497161412)) (node (lf 15772246187) (lf 1004413780866187334) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 9002920925262728740900) (lf 81000834017453136398098436)) (node (lf 1581201) (lf 112163608428588) (lf 1581201) (lf 1581201)) (node (lf 184725470298188) (lf 828743701672427540) (lf 184725470298188) (lf 184725470298188)) (node (lf 2023543) (lf 801722100888010760) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 12483584058) (lf 8117450195821876772914) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 981886979388637242) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882133) (lf 1004396186532397094) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227422780) (lf 6567707499954620760076) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86322065875085) (lf 9298023783451228373008) (lf 8117513256112264724548) (lf 86322065875085)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 9002893890470824935436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 1098959680724336660) (lf 13221601413)) (node (lf 12282290311) (lf 7084387479601361141788) (lf 12282290311) (lf 12282290311)) (node (lf 129207314800843) (lf 860277698176778252) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1004421477716131914) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3473791) (lf 7453331373773036159014) (lf 3154255887)) (node (lf 1089971177395601554) (lf 14362001452) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605092909203) (lf 1004418175557320724) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 882795691481792520) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 1080976071694614604) (lf 846777891995222072) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 1116998268757901376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 122606687420454) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 7305649320498383061004) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 117657408552976) (lf 9003002015344788996178) (lf 6936696433977169445004)) (node (lf 17248559289) (lf 136355548954736) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1004421476508172344) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 7231862348601457147924) (lf 3424537) (lf 3424537)))) (node (node (node (lf 891803995751956615) (lf 3178841) (lf 6936777502612443775012) (lf 891803995751956615)) (node (lf 58827026554891) (lf 7896125283639350624284) (lf 58827026554891) (lf 58827026554891)) (node (lf 5167947789) (lf 882782499154460684) (lf 5167947789) (lf 5167947789)) (node (lf 1974511) (lf 1098993770618060882) (lf 1974511) (lf 1974511))) (node (node (lf 7600842263877932630150) (lf 1134996725959720976) (lf 7748434245155675324458) (lf 7600842263877932630150)) (node (lf 3825508373) (lf 11677630510) (lf 3825508373) (lf 3825508373)) (node (lf 51133264076869) (lf 765702102982148132) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956054201) (lf 882803388063301640) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107210760) (lf 819734300642705424) (lf 8117513249515194957880) (lf 84628054252200188107210760)) (node (lf 35738222026797) (lf 1638484) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294605) (lf 1004413778987139114) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 7231889365801174908940) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 13422133272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125907840344261) (lf 111063492976714) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 945860937725395004) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 6567806583544469602324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3178857) (lf 7231970443788607258660) (lf 11476787339)) (node (lf 1433647) (lf 864791188308672556) (lf 1433647) (lf 1433647)) (node (lf 5302214671) (lf 105012756545548) (lf 5302214671) (lf 5302214671)) (node (lf 9224480056519836713138) (lf 134153237332072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 117658683621420) (lf 8117459198623085019178) (lf 14161191059)) (node (lf 135802102669491) (lf 1116992771199762486) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 1004413778584485924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 1098981670956531720) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 85771570872336) (lf 909830485801779260) (lf 14698111115)) (node (lf 8389107757) (lf 13690896460) (lf 8389107757) (lf 8389107757)) (node (lf 121510733389981) (lf 1004410480989077554) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050865) (lf 7305739392490930634764) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 105558753935384) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 105015306240008) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800420) (lf 909834889686761540) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522871) (lf 7748461254658811691028) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 7231970434992514236436) (lf 155655)) (node (lf 4362346521) (lf 1638424) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 103360468844552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960523) (lf 972885278027612228) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 9002857874867945439268) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 102260219002924) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 1099000914021089292) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131093) (lf 765688905285599240) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161436819) (lf 131952334995500) (lf 1098971775352242218) (lf 14161436819)) (node (lf 135801968418967) (lf 7527136375461634375738) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 972867685841567780) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 945866977925742600) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069837) (lf 109960826814480) (lf 8117540273311982485564) (lf 51129237069837)) (node (lf 139100906021021) (lf 131955086458956) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297944732) (lf 1004413779524010034) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157563659344281792) (lf 828739304229896204) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 909808495569223700) (lf 1409359877)) (node (lf 6778363941) (lf 1135026961187029016) (lf 6778363941) (lf 6778363941)) (node (lf 58829174300683) (lf 120952655151112) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175112397) (lf 990900776048754758) (lf 16175112397) (lf 16175112397))) (node (node (lf 112709673787525) (lf 3219847) (lf 9002983975657512042532) (lf 112709673787525)) (node (lf 1466419) (lf 112155823800364) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1004406080929234964) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 909808493555515400) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 113263120769102) (lf 9002956961756329164850) (lf 85771907383428)) (node (lf 8120639513) (lf 918844288031883328) (lf 8120639513) (lf 8120639513)) (node (lf 1549287205854937112) (lf 1004406082137194534) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 141304224719069) (lf 7748299120674179547148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730843) (lf 1117002668415320080) (lf 9002983993249698086980) (lf 121508719730843)) (node (lf 1581121) (lf 1117012562409111636) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1004410481391730744) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 7969939272735994298380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3342673) (lf 7969741127546529169444) (lf 1105927)) (node (lf 12416508069) (lf 7527136358968959959068) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 860280996711710732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 122609103339594) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 734172510832263184) (lf 7969876236634862157862) (lf 5301723143)) (node (lf 3825623061) (lf 1135043453861691436) (lf 3825623061) (lf 3825623061)) (node (lf 8929206034056095482002) (lf 990873288258060308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 1098968476816801800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13745439023113) (lf 1597524) (lf 7969876246530466807864) (lf 13745439023113)) (node (lf 138001394393259) (lf 136352327729216) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 860288695306485802) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 738667311682322444) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615890572) (lf 9298275985030361579536) (lf 1098999263142936668) (lf 8117414157133615890572)) (node (lf 680003) (lf 122605479125012) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1098983324787834936) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8117306064141126238228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188963496839159814) (lf 3391835) (lf 801730900605157412) (lf 1188963496839159814)) (node (lf 1053944579064422562) (lf 10469670940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713566560397) (lf 909832137485139980) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255332403) (lf 118754235899992) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 7969822195638356869162) (lf 10035172900632860393480)) (node (lf 7852236821) (lf 864791189650931766) (lf 7852236821) (lf 7852236821)) (node (lf 64327403610133) (lf 1004403882979688484) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315055288) (lf 882806686598234120) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3959660571) (lf 981863889643962384) (lf 990893080071340088) (lf 3959660571)) (node (lf 8389107771) (lf 14362935382) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 1004423674591936554) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 9002776796880513089548) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 819750793317302296) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 76972189384712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 1004421476776607804) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 6789203541226405904404) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7969840197942238478356) (lf 1138821)) (node (lf 12953329809) (lf 13690830872) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 122608700391432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 107764958167108) (lf 2056427) (lf 2056427))) (node (node (lf 42333143965709) (lf 3539313) (lf 882795693897973796) (lf 42333143965709)) (node (lf 131403384971431) (lf 109964048203820) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 860278798225293332) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028069) (lf 882782497342062600) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704425491) (lf 11678277678) (lf 9002839868166017318962) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 109963645714490) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1004423674189283364) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 1098993765584617480) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51131384569877) (lf 100065222246416) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 9298276018015710412876) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778331) (lf 1004421476105519154) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 8117414146134136815628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 945837292588253204) (lf 2483134469)) (node (lf 30239724199943) (lf 864776894657429532) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 14966128648) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573144292) (lf 122608834904134) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 6789167522324991524902) (lf 7526974222789667537028)) (node (lf 32439284424723) (lf 1080976068271767596) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 891794096455729172) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 81370839941128) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 1638563) (lf 1098976173398753330) (lf 3691192343)) (node (lf 16711622839) (lf 1135017070146060352) (lf 16711622839) (lf 16711622839)) (node (lf 16644776150) (lf 1004411579695415334) (lf 16644776150) (lf 16644776150)) (node (lf 16980549853) (lf 9002677717688710758412) (lf 16980549853) (lf 16980549853))) (node (node (lf 103914654638221) (lf 8043699229632225706000) (lf 972886378143219782) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 119861129461846) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 909832140437930040) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 9002983962463372509196) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 7231889378995314442276) (lf 4764803079)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 1004400582834143244) (lf 5167996997) (lf 5167996997)) (node (lf 16040911023) (lf 972892974609006674) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 918823943845543952) (lf 9002920926362240368678) (lf 11745239183)) (node (lf 7852236851) (lf 927851486078681134) (lf 7852236851) (lf 7852236851)) (node (lf 48933972369429) (lf 122605479460884) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445145505848) (lf 1098969576328445960) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759285257) (lf 1135026963804553306) (lf 7969885253729721565240) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 13691846732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 882810541734133802) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 6789149493632830849036) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 918820090991050776) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 105014769737770) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 882808887433527356) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 6789149498030877360148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 7305739405685070168100) (lf 5033271307)) (node (lf 33538124898341) (lf 131951865233436) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738501) (lf 1004418175020449804) (lf 14832738501) (lf 14832738501)) (node (lf 16443662547) (lf 1099000919121363032) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 100066497314860) (lf 7969840210036866383914) (lf 1204243)) (node (lf 1499191) (lf 13423263798) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 882795693293994020) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 101162049536008) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 1134986279256260624) (lf 7969876248729490063420) (lf 10537361555)) (node (lf 4362575917) (lf 16913072252) (lf 4362575917) (lf 4362575917)) (node (lf 68725718491165) (lf 1098971775352168490) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067577) (lf 7748434228663000907788) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 109963377033240) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 122605478772744) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 105015977771068) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 7969795161945964691476) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7748515297854340235284) (lf 1204359)) (node (lf 319523) (lf 113255335444504) (lf 319523) (lf 319523)) (node (lf 13490503876) (lf 111063492804616) (lf 13490503876) (lf 13490503876)) (node (lf 16040943787) (lf 1098986069003329604) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 7969903257133114802212) (lf 81000834017446539126980612)) (node (lf 1433745) (lf 12885426220) (lf 1433745) (lf 1433745)) (node (lf 5302231057) (lf 860285395295158292) (lf 5302231057) (lf 5302231057)) (node (lf 136355885498596) (lf 1098955282677071880) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1677893637) (lf 1080963977066709046) (lf 8117414167024857743410) (lf 1677893637)) (node (lf 4362543159) (lf 112162668904506) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 1098983323445657636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227619420) (lf 134148204068872) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736280076) (lf 900825488254566416) (lf 7969903274725300846660) (lf 85837127663781805736280076)) (node (lf 532543) (lf 8043744299713359953998) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 122607492726834) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 7748515293456293724172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 9002983966861419020308) (lf 4630814725)) (node (lf 12282355879) (lf 10469343260) (lf 12282355879) (lf 12282355879)) (node (lf 113813212455051) (lf 860268902083624972) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573095116) (lf 945866978798223434) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 918820095555379332) (lf 3383707) (lf 6936804525309719674918) (lf 918820095555379332)) (node (lf 133603213598867) (lf 688172) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 801730896981164040) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 13690830883) (lf 7748479288848530505784) (lf 5838659591)) (node (lf 33539064487979) (lf 9298077853035035983936) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 972868785353195558) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 6789140486433576091660) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572181645) (lf 8043708236831480463376) (lf 8117540285406610391122) (lf 121506572181645)) (node (lf 12953559201) (lf 131956025983066) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 6567779561946705330196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 765702103586127908) (lf 11208417415)) (node (lf 58827831877675) (lf 13423050780) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 846753702135431180) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 1004423677276291154) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 9664225296) (lf 9002983976757023670310) (lf 11745222791)) (node (lf 4094107685) (lf 9150503890549486485550) (lf 4094107685) (lf 4094107685)) (node (lf 64327135158341) (lf 860278799299035172) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 1098971775351734280) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846089) (lf 702640708586242064) (lf 8117477220718175928376) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 13826064462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 891806191083634730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 6567806579146423091212) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 10469212184) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 122608700391487) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876165) (lf 1004411581171810364) (lf 1876165) (lf 1876165)) (node (lf 3309861) (lf 7748380189865518874644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403029131) (lf 3228003) (lf 8117396144929766834212) (lf 10403029131)) (node (lf 1351112876580225060) (lf 918829986595848236) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 990904631520952460) (lf 990896930777956364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 1098999268176199772) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 105564055535660) (lf 7969876238833885413418) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 927841584434233398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254355) (lf 1004411579561197604) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255135803) (lf 972880879511109640) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 702640712344371216) (lf 891816087292264508) (lf 12550627475)) (node (lf 68723839311917) (lf 113263388508236) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121517887267174711324) (lf 1004406082942500914) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658034753) (lf 9002812825677532119052) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 12482723864) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 122606686879752) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 1099000917242314812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 7231952420594004721684) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 9002893894868871446548) (lf 1335443)) (node (lf 1368227) (lf 688152) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 122609640030216) (lf 1663051) (lf 1663051)) (node (lf 16980517099) (lf 945864786217418822) (lf 16980517099) (lf 16980517099))) (node (node (lf 86321394720907) (lf 3449251) (lf 8117513238520078680100) (lf 86321394720907)) (node (lf 1974465) (lf 13422460972) (lf 1974465) (lf 1974465)) (node (lf 184723188580368) (lf 1004403881905946644) (lf 184723188580368) (lf 184723188580368)) (node (lf 8121147479) (lf 828743699054886920) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 9002893911361545863218) (lf 85771907383428)) (node (lf 66524816023607) (lf 12482936890) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603545) (lf 860285396503117862) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599029) (lf 6789068428839538032652) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386186389) (lf 918844284810657808) (lf 945863680867319876) (lf 103914386186389)) (node (lf 1581247) (lf 136353267253326) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 860290895269298232) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 7748542315054057996300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 6272640672762163413028) (lf 11074183301)) (node (lf 15503646887) (lf 7527109337371195686940) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439435) (lf 738667311078342668) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 990902975072010314) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3506559) (lf 7969840207837843128358) (lf 5301739535)) (node (lf 1089973376418857106) (lf 14630469676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1089990970954113218) (lf 972882532805312532) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122665) (lf 909817289648668680) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 13825761358) (lf 9002857885863061717048) (lf 12282159239)) (node (lf 103916399648939) (lf 1135012667535818816) (lf 103916399648939) (lf 103916399648939)) (node (lf 50033349713947) (lf 1098983323579875366) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 7453223273088327909388) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 1098993765584797778) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 138554572243056) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925283) (lf 990896933730746424) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 7305649324896429572116) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 7231925407792333471780) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 8043699236229295472668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755149) (lf 1004410478438940684) (lf 6241755149) (lf 6241755149)) (node (lf 2105585) (lf 1098993765584724050) (lf 2105585) (lf 2105585))) (node (node (lf 1187857) (lf 10939105304) (lf 8117369126630537445418) (lf 1187857)) (node (lf 7852204069) (lf 136351119769646) (lf 7852204069) (lf 7852204069)) (node (lf 64327672078421) (lf 1004396186398179364) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284696) (lf 972875381952888840) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107194376) (lf 837748699420622864) (lf 9002956965054864048184) (lf 84628054252200188107194376)) (node (lf 35738222026781) (lf 131954818023508) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 945849386612178986) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 7748398199865981878284) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 112155286667288) (lf 1319067) (lf 1319067)) (node (lf 112713432342661) (lf 122609640030271) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 945859282216828988) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 6789167512429386874900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624270987) (lf 3211625) (lf 7453331372673524531236) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 918834384642424876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028197556295) (lf 76972794044428) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 134148204068959) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 119857706909740) (lf 8117477213021594533930) (lf 12013723795)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 945860936114782244) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 945863679390810120) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 9297861653864642740240) (lf 9002920938456868274236) (lf 14698373275)) (node (lf 8389107741) (lf 1117004865827668044) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 891817741525762098) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050817) (lf 7453313345080875483148) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830105) (lf 12885426200) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 122607492284424) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843598311524) (lf 909834883244310596) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359035) (lf 7969822183543728963604) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p41362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x335473084d91c312c3680a918509b245d2261c10709852a2e5868a9906be2a2a950c039243511c601e847086a70e841a943e788c60f9a94fc04307cd4a7607e84c4a537165c29752998b2a165c25f52978be617bc3b54b0d86d20dd45865295879e03f426152938dfe0d4a916c77d24594a463bf83bea51f0f3c261528d8bce013c2ff928b80ca4a2644087a390de1e8a943c0bd05014a1610583870b024a021aac3a106a94a0e1d086ff06a94a060b981c2a4ef1874042826a845708742ee822a953b49dc54e527f8b9617fa325c64f0c9617121eac3c107a92a7610c806d04c129464cf8a51011a2a7293ec52116d949ee93d815702a23c7a93dcf83029e3ca293cc5cb07b1466622f845d08a6466293bc7e30f4d49d67698fdf02a2439a939c7710e3549c61d0866d0ce20d42936c21d24d920864378820a4df177434947b790de1eda936c03b045549ae2ea87310d2549a63998694a4cf208c3dcc8090f713c067868f1509ae3c02932d26509da135478752659e1a136c78a52638b5e16c438552618236065292fc63d073a02f413f525d8ee60eb292dc0e513614966920877b0ed5495e1e585990b2e103a92ac0d101d9494e2e2868d0c59494608384c685eb0e6c17a406180560f5c030924f8f3a206a926c02b07ad492e1e5805501b6103a15ac02115d60ad4187524980f61112923c5970c6e00840b781faa48b202c3f5c8b70fd5490e0f281f701d91f0e45687c2a4831bec37c85c4816f185432940b38166003c05b523d80f6111a247c59901b6123a91dc07b089148ce37b816d067548be1d08707245b190c3b5522b8b2a0e84384876aa45319ec08382bc838f19ac2e286a90d2d07160e281df038d48868ee915b80c61f543cec8a70f392d2e07d87968b67175c2ec90750baa45942da85b1228e16cc17482e505a63ffc89c910b01f60afc19f90e704523e0c3cbc0390f1706d408f45b39dd6451c2ea878b0b6645541e291650b8e1f5c3cb882107ae0f6422b845509de3e0c8b08fff007206dc91e81208f1f206443e83d90d0e17fa374c6ff0ed51b96374874f0dc91e2e01580292476451a2d9c5b307821e2a2d9c5b30f17175c8a345b3a45217548b285b30b5e48bc41087970fae1e2c22485d90baa45942da85b120ea11b417482e505a63e0c7ff9139221608a407d82bf067e439a3c5c5d522ca48a4917881b0f1e1e741e8878b08663bac2368f83083a039403185b30b5a011c027922a8f171e2c8b085d522ca48b41e8841d08b62d2a3c5c5d522ca48b49148eeb245e206c3c7879d10321e2c42483d1246614d42a1922122b63ffc33184b7000e11a420e8b4b08ba3e0c01c81b7015e037c0315235807e049a919d2290b6616bc2348448a45b13bc27484d71ffe45848ad80fd245948be2e385b30b5e0f5c1ec844d09d2135c9198448a4533bac2ea91650b8e006c03d8f83004a175c8a383c1245e48a41ec9235245a4582917ceeb00f63e0c012808521ce48bc2e388210f2e1f5c2ec91dd20e948fe0728096a46b118422a9234a45b16cc2d884d7245948f63eb879710420f042ea91650b8e03f48ad84d707b148ee2ef9074a47320843cb92378fae477291ad15500f63e0a919d1610a86456a918c6b702860c3a917c2710bb241d2916d15b0a861312418c831114a2062915c40b229d08a6018821904e2174c11452298782489c7ff801b001e0f4c1eb84e9006245847c181b70241489e2e7803509de0f6a238c47107cd489633c8709057d488e35b81430a29488629a854322b60f1c33180f3096d1ed644287b4a43f1efc43888a0a43b1fdc45b889882531bf42aa412382520044091521b80f202b290bc3cd242d4866905811ea42f18740428446a42b1c1c1a8521380f20a0c1345211823e006c90580eb0159482e07c80f703f51f6e90587da891f194424751eb844647aa3f0c599091d1e663cc87e0905b21bc416520f914a20c2906c3c907cd20963c58824a417229443e51ff879247fa3f1c8a50fc522464138832909f21f444892028f271e4c42752098bce0fca903c46f07cd48162ff887f8f1e21fa901c5ff0b421a2a413c78f104d480641a889710990f961e483e48fbb229c3ee51ff8bb60f9a8fec0fb024d20e63cb8838a3f722943ed51f9843a08aa8fbc5e90bfd47d607e8126a3e7082c05281be8c6f04f40a080208c6718dc2d7863295d704fc09d802094031bf40ba855493e71654219848e83b7076c0e986f1067a1c743ff88b711510ebe1cb83ae8d3703ec15e46958d3616c434a49ed93e62804193831b13d928064f98aeb063228024f9c325062e0c8c4f951f1a3e20dbc1ad8a88a3e32c2c1b18a96a3df0d8c58451eda3da132426e9144a3db451c268915aa3d703ec33882bca3d307840f481c2a3cf078c0f581c2a3cb45a41729076a3c713a4268915ea3c30be419951dd842a08a28ecc21f0b720acc12151d7a3b247748eb51df9ed63ce41698f92a3bb477484382c5223547668ec82db05860b5c83451dd85920b7c82e51d7a3b2475a8edc0fb0042170415f51d9a3b20b3c172905aa3b341ec165910ea3af41ac88482d3227d475624a8b56a3a7014c02b81faa3a32ee428e8baea39300f48e451cf8072049a8e6c3c109ca0f528e5d1cb239a00940148f18a39b472c74c802f1d05472e013802d00663a128e4c46707cd) (ReplayFast.packedGroup 6 0x4cde1fb848aa66b462c80784ef22dd4cce3de880f07614cc62f8840ca59f1bf4967532f87f61232996c5af0b7a1a5a971c26904ca1874971532b854218ca994c5d923f14c9e1fd8490a64b0fdc2095323875e065c990c7c510254c7e33a86b8a48f0294923531d82de05c4010531b82ea070a98cc66f25294c5e18182bca62b05cc94153138bb61a5a988c6af0ed54c3e3818353261b19d43b5530b8c8209fa984c20d25014c1e01f91f8a60b21fc3ea53038e0e0d52980c1eb25054b5e1bc92d6a5ff1d7c14952fd8c26099a97dc77325f30ebc97bc71d25eb225440652f384a20cf243cc87925e3215c27e52ef82ea4b3a976c20b0152495296dc59725b54bae3848558a5d3162c2ab52e78d4a04e427e40af807202ba972c7bd02b14b8e0bf8556a5c31f0c3e552df8e3a1f1e3e388b2a5bb0fe42e252db8d6e1daa96cc5d707c54b5e3b983aea5ab05d42ab52d38bea1032968c1eb01d94b3e2198556a59b10dc04352cb8866123a0edc6f10e3a076c45487eb04fd4b2621992c782fe1c242ab52c5822a0652961c203250f1de41d75279874a1664247876b086a19ac2e2525d84a209fa13dc3af04f61fa4408525380f602d2926c6fd0aad223e40a888ea45b1e2440c52138f7e204a908c793103d22d644a88b4a41302a40df520380fa476e04287e0a39b077443d4a8b8c8e1242526c3f70a2d230608388bf8cf60afa45ec00d002e049a3c7c5cf0f1d22ee01c9210856b0e8c15a48b78baa494a456c5c9240501861e08060915700a4910484f8b92213a453d0c51499229611191da8a83163c2a0489f805649e237dc6fb2459225e10f8a8a87cf0f341f3488b873a4a1a438c39724b921be1e0924c90a70f0c90444318442484a1d8c397076109fe1ce827e84c30864130425f8432097a1fac3c508610fbe1e183ee87370f0c1fa42f787360bda11ac217046908c610b82308467085c1194281873a0a02216c3c508590eb61cb83ac87570e5c1d543a9872e0ea21ebc3c107ad205e01a91cc87a70f041e943db87820f6a25ac3c709690fc61e183f087e70f0c1f944b1878e12c225cc3c7097112ce1e384b28f9b205c3e64815902e2052403c817100d1ff640b87fc8fe3205c3f847c1902e1f020eec87103b9202643888528f8b21c43e247af90e21eba3dfc8710f7d1f6640487d88f5b20243d647a590121e92005c86f0015219643788648f5721bc3d548899116222241dc88b10751fa644587e88feb227c3fa4857913e215a44ac8ad1155219e4568866900322b440047f3915a1fca3f3c8ad0fcd21de45b88768f2b22dc3ca47ff916e1ffa3fbc8b70fed2216442889490db22144364863910a218a435c89710d5210e44b8842906b225c41a47a9912e1ea242fc8a710bd2106453884090e722944394789914a1e22424c8a510911d2e45e874a917323043a548b591721d2a43dc8bf0e9521e645d874a90ef22d43a545ab90ee16aa43ac8750b5521ce43985aa8fa321ec2d547cf90f216aa0eec7cf03b91f363e881dc8f931f340ee47958f920772005c79500151e463c8800a8f1b1e3400547898f12002a960c04124190ce61cc833886770e6419d433d87320cf227dc59109f513f62c884fc8903164c240442b878a10aa217c3c5085d10a61e28428896f0f1c25b52bb84424aea903c3c9240d4ad62ca92b4a5570e8495541298b2a04a2948c39f252111c61e48470a53f0f2494f529387424a4a942c0a925094a761e7929ca4930f3492452518cf6494291dc3cd2475489e1e09226a44b088c9125233873248ca91ec3cd247948561d09214940315fc5004293874a0a4a249c59909250996110826484d3088413442678442099a8e4c3cd239115462ca855087c70f241f1444b879a112a222c3cd0889110e1e684428d37088c34d448d8b321232245c599091512462cc8490861b0e8c186431187460c42189c3a3062512fe1e784be86af0e841ab435187420d421a7c3a1069d090e10f824284d7088413542b984460ae215ec2230579131e1e784c689830f3c260440d8796103228cc5970a31145e2cb85168a2b165c28a430b87460c2a187c3a3061d0b0611182c08577088c15d42bf84460afa136c22104d9103e1e5840e88170f2c20544078796101a204c3cb0811111e1e6844688930f3422444c5879e1312288c5970a21144e2cb8512877f0e7c1df49f38c8e27ca2acc5950ab115562ca85548aa716542a945578b2a155a958c3cb25614a661e79298a4ef088493b52238b2e488a914c223245148c61d19230a3ff01048ff52bf88de18d295ec1b902451ef644f87bc8f971f2c0ee50c9806a0f623fdc7fb10b321c442c47f9913e1fe27e9cfd321914aee142807d04d14ae62f986e0a40f175c90352b78c3e18942e252b582fa04a2959c05b08314ac602d85f5081d034e06b80d300410f661e083d8a18b431426684e709c6405a862d0c509b6135c80c50c5a05613bc8cd4fd78dfa15fc39b44c3879e130a7e9cfd31fae13bc8624fd389b6135c7e952af89b64672956c4ef09b6467a3e3c8170f8d15060b686f709521502955c6ff06a14aa6291851d14454a9e32286430b89227644f889c95170a0c1334a4da03e469c26791a0948740ec8d584d92379130e33d84c294732a2c5268a4306ba28e2952c5970d660ff428b50c99fb6434426c90c8a547)) (q (ReplayFast.packedGroup 6 0x283427994130eba0e840f683a3074a4a7c906800d0022010401e8243248616e4160928f2822156465989a91c3e03944d584a9135d2c5629b8a5e941b2834a098c8f281a0e843b381f707460e941cf929f241a0f8c006800f0022010401e82430922490c2db85b9088e0b04a088cb3162a14ac12489ed03ee1d9c2488da91353039423d89a8962b03944d64af3848600349064a0da8261d8c647940d03e6145c5068af3241a2de40208119197d2bce64783a107460e94579920d001a004412185b905812bce1d194130ec6323ca0681f30a2e2bcc1d08b15141a054490680410552325aa09d413191d505e3c9882aa82b14844de4961904e1e324aec95d063e2582a09d40d07421d9c0fb83a3074a124494f920d001a003c0088041007a090c2db85b9088e0b04a088453196732cc67c82d11b05504661b8c4b05a230f2a07cb57092e2692a06c3a3074a502e2fa805b048550262db80150485501e0da8736a80b184491d54038bae4832a00c6bb0a654ffe03787d70f56026a1f7c5e707dd4ff62a1923aa7f7013c0728062a7f301cc305842ea7ef1cd40dd8390a7eb060c1c853f38bb611c29f8c47324194fbe1d083a327d3041c33d82c0a7af184431653bf807a48323f8c7f1117134fe1d083a527a5349654c831d1501347e1d083a525f9335e0da838a991f4fa41d0839f19ae0e346478d2507420e8c68f4cd7991e4efc66b83a107464f5c6928d1f85ce0b3469f8d1f27db19c415d53d7a7d60e840f281ed073e4f5a9f5c5d924d94fa69df8cd727cf00fc99453e5807e08aa9f1c06d01354efe9df8d1f05a634fc1658d2527c30e841cf93bca7bf1f8420753dd87460e7c36d8332a7b706dc8e747fb8ff64e729ecc66f0e5e1a629ebc735037e0e2a9eac3a1073e0e329e9c07904c94f4635d8332a79f175c23783e2a79b179c027839aa797179c93f53c9874a0e7c15253c789fe4a529e2c0fd02494f0e4f693c18eaa1d8c37053bf87420e8c15d935f0ce2323c1748d3ea77b1cc41c653bb8cde4a729cdc52127354ee61cc86f110ed2c161b3837316094ede3fb880aa76b2dac5ab849913494ece25e8518a61b19e498653b183c61f829d7c1e90ab14eb63f08491087a4b729d5c0a90416070a9d4c04d0056019492783d4a74f13f41f48416a74b05fc3848554a747032c0668020a743059c378833aa73f1ad4189539d8d4a04e417b539b82621a7c27d48038ff2200a96fc36d25bd4e662b3856117594e5e190812f0d420bda9cac5210a462e8a9c9ca0724fb49f45b35391831e0644794538f82861462082c69f0d990406082810103f54e2e10383730ee60c8c1d6537d874205cc0fd532781b2191c993531782e60d52978c20b01520334076443982ea10e42ab51dba3b24c5a591c251270d2b7e11b8292902304e435292f1101d0ce68ed881126b2082c9be8ac3173e12545c4858101524a1414b8b2301da2b7c12880b923ce0a749858359168e1fb43f587790fce20044058277250e0eac0e482c506714df68ed8bbca6b32ef44e18499173d4cfe32880db09214b3606a92cc971b04e49ac4ad7814610dc23b4811a3b62b5c4088295052e194406d848f26fa12441e684690c2218ac5c6931505060e1c0b99293038a4c1c111824d06660acc2e283f916d92e36315848f086e18442348465079a036c32883a50b3249dc149821f049208ec11c8237048a49042e28b8d267e1cac3b586750d5e19cc9c5816f271a06fc0f08108a71b06ac905538b804201140cf81ab028a07ea99fc1c524f34d7c8eb4b8d8c56123c1e692410ca21c9493c481195ae20448ed933f26764df415285810c4608341c4929104ce070c0e28249049605bc5c69389808204929c3c2a921b14e1619e83af27072004406533fa3b64cec1c3937d054a16049844ad79022476c99f8ad7262a4e0603c87e8a67f0a5c247846d26f92b5e8ed8ad726fa0a943118473014608341c4929104d209241258b8d95862b7c591836304a243cc876904d2162173401b85e916334cfc1eb4ad781120a740548b8d16322b5c59a87e5156120468ed844d26fa082c92a8089013e0a5c14e87e9262a2d1c5de8ac315be1f9459147e98c2609a23f2c63d06ba094413c87e50fd21fac408827f039a4a1a8edc2a123b54916922827ea62b0e1c98a51db853e0a644e18b4723b62e7c24b86291711476e56f80bd04122b0c32386290c3e2e2404893810e762c8c37f817325064de48ed82688e7709441ae873aa7030d641c38b2304a21cee13c87e50fd21fac408827f0e760eba9bed37d13854dfe0b99292a6fb2ef424d8b88a6f719c434b526182d2158493052e3887605fc9718354a6f307ac95d8354a69b1bdc9a653778baa1a4a9bac04d04694dce2d8926ca6e3186c135536f822607fc0ca536d8dde1c729b5c2bf244a19ec2aa53698eae1ac435b92950aa94d9e3ab9225061d4d9609d830aa6c7074c19d5361855248ca9afc0fb05714d760a1851683b709440ed534d84a2497c9a6833ca6b719c493553598d4a0bd221dc43b02fa155a9abc43326ab1d343a893538aae4d460f587e0a69f1f1c0cb534d90021fb296fc1670de24b7c0cb534b8f7a1f2238dc7c70e354d2601c80aca68f07ac2ab534590fe21d29a1c09726831eb4411533f8bfe4cf643f881aa677082c92a5339807a481a987c3a1261d) (q (ReplayFast.packedGroup 6 0x342c0db91f493d70cdc4f54ab599c230f455a8c8907420e7c1618cd719d12ad61638ce08ed31e64411425784ae50643b48c3c8f631e243d84769a7de0e841d183a5073e0ae49af82bb003616f4338826d19b650841c68cff19da322426c83a10ed20e941cf838b037628046858c2519f214dc58e8adb04a22ad2a10cd1719120b9c674541987420e8ca06c2b9057600442d891f8a81347ec11954058d8628e212bc225286e326c12b8ccb05d2355473e53f58022006c05853ed802a02c2910c0111cbb006c05a4d7f86420ca45734d59809a50f26aac3a107464fb202fc04d029e017a65cc2e92841326e1d183a126bd31862d8941895970134032425787420e8c9af8c6127de0e841d1825719722b2c26b93ed19a1323e2ce8c67845a0932565c3c10b3a17a41d1839f17d6013444f8819103647ec43f823524fe0c6c35d83331935095e6308037078216742f493ef042e0e841d183a505d20ae415d80ef003619842de867104da320c6b68e5d09b2319c8ee83d9103221cc12a82571595319e1e0859d042e1f4c3eb884910e6208425b860b07b614d4724844d2809318615383a107464d7ca1082e9195130962369404935314dc2174853809e51322cecd7f135211cc6bf89a908de319ca2988530b3a17342268c8f07420e941cf92432812355415286550c5247743eb87d50f5621fc63093e327ea3092630c8530b3a1734647940d28a23182612d41f27c60394612819118093556633945310a616742e68c8f281a311c6aa8bf9009e03949104c679afe214c4d48c8f281a1d9c0fb940928b6513c63382711aaa119424892431ab25126072847b1371319e64794090b3a26a4226940d18c2311ca25846518ce11ec0399448a89f513c6bf545d80c64a242fe545b9352516c2398be4a8b7323ca04885304e22fe2a2ccc5b04e2353aa2bc6c70bfd515623d842c9aff323c429859d0b9a08946bf545390a600dc017802917ca302ca27c4731351513623d83f28b3b323ca068e2b13521d9c0fb859d08e611b42498e43082e11ec5ab459d985631f4a26859d28a5513663e945510a608944d48c8f289a513c6b4860b1c8611946bf545590a6323c13894091ad1514e647940d1c56013c4298225135211342cd943708ca390c23d806f11220fcaa26cc7d10a630ac01491dd191e503471589a9089a1f4c3eb920f1042513470784651c8611ec037842ca89b214c01489a9089a0f5a429d45310a651345f880251879514ea2688531352509ca295445a88a00ac0128c5aa88b302c0188be490a7214ca2289a9289a514e2398ceca8a3179c2fe544fa812323a429cc8f10a65134a048cdaa89b09146474853991e0914429544b97ca013c6304853a88a26a42268c8f281a34446798ced187a11940368cf908f6182c2168833104e214c0278bf0a893182c4298891912210b2a23c00d07c951166479445048a3442a22c5cb13521134647940d07ae206c43f88230f4a2064412824519e62fc4a0dc04f0bce506aa21c66f251d509e01b942695cb2b941908b2ca883493c1ec543f80da01bc6a794131bf950f601583d9249e018a4d4cc8f048a26a2a1dc0f1193550e6015882310361e9443f8065064249fa53ec321065229f2a1ac5b70c6950261d083a3074a099ca048264935326a4a1a9437a86e17342e58ceca86f383c2e98d10a86b26a46bf8c8ea867195431854318caa18ca6f4c5d51bd150be2d685b70c6150b61d083a301f60b0290fd21f02b150ae308923ca84f00ac5f854198b7a18d29dec5d50e5e1a42718c04f00c937a63168dd38b7a1a4a6bfd4271afe33b46bc942b05960b4470a8dcd1952175439894189aff509c1d1839f1afe33846e98ce517e200ac6f48d170cca0b3c67493d50e1a1cd468584e907b2207c44293d10d1537a66bf942719c2374c6728de919120b349f08ce89bd31754a068cf317e2013c0158d110bce07cc3b193dd0a2e3414a0c872f1a1613741ec8819104a0e6c27a931919fd374e1d0839f05920b0c68b93bd19d135fea168d7f05960b441628e310baa37a49ea8dd2a8330e8c1d286990b72090c9a2c00d002e04926e9c037281a37bc6e98d9f27ba378c602941907b2132c34c866f1bb937a601b940d0e621cbc6f78dd31b3e37a49ee8de309ba0f64a0c8c049c6300dca068e311cfa37cc66885e71862013c9a283d7024606e40da8e7708c2320a6c4c7310d3135fea13940d1b3235fc6ca942f006e36248ee542f87420e7c68f8d4504de4ef46ba4d898baa1f5c3ea882110fe0f649e586bb0d2e1a54337872f1b1213446c8542da84e0b4c16f82491ae150ae67682d31af150a6027814f00c9509e1d083a3074a509615d82b90b72508e00b8242a8430e841d18e1527da35e26bfc3a1074635fc9f68e30a83f01b404b47d18fa250763ec91dca837214c03184990bf9506601485e7009e0e941cf882310361e9443f80630bfa037c32a82a4a8270e841d294118c3a0214136534587460e7c411881b0f4a21fc03285ff064e1aec1998dc6a60b216443d49a98bae26a270fd3450bfd36a698285fc935f26bc5c149a99352323c12487550ec6300465986e1253e47fc5f882dd17d532ce1d1839f13d92836305842c935f2e242908a0e9353323ca06876703ee0e8c1d2849113524834006800f048616dc22349a9991e50340fb87670922) (ReplayFast.packedGroup 6 0x17a402685fd00ca018c2908499173150cea0a8c75293e52cca198c80a967132ca5b8c6ea95f03f42635433878250cc4408821113e2fa2a4fd41518ea32042e58c3b006a13941ec881b10fe527c64386c12865527e61d8c81282a31d4272949f0d7600d42e583d9103621fca19549f987600d42e58c7509ca0f6440d887f286631d43638c531876527c62c926b0ce2313c168824b1881527ea578c3aa82b32042e59415187600d4a59949ea95f175434b8671059a313aa0acc81295e1754a0a8037260e3102a0ad4150b96165c0f381ef0b2a048c29781c30d761cbca1985831102113441083d6a95f52dc6378c810b96165c64394b509ae0f64a57881aa96f165c2ca94aaa46b03ec91a54b5806e4f9c620549fa93e0f62a59c4ef09b2321c63794b18cde4a62a57c87f295250caa56c1bd0b0952ae07e84c0a9531aec29754a78db614baa52c3cf24a1528e39a94a18372161aa0ad415292a172c1eb949f903621fca19949d8d764a6aa4dc3b30665526640d887f10461e9440c88252835525e63292b11889525601b803518824f9c61d5415889a5244a0a947b18f552462ca8599291b1844221547b8b2a1cd42c154338b96165c2cc93cb18ca4ac48fb8c44a82b11542308c6aa5f318cc969c62f0c2211da968c70902fe0d5291bc7730dde4be278ac35b05aa48ca761c05b25a53abe3c086e68dd31df43744ea5a67a17f274ec1df25a1296ea0a89c2935301bc22c89a88fa31f4416982d51d311f4674e82e91d6d16ae25387d10b56296c237926494b7010c52d8ec70b561f440078ea50cd23b8c1718efd1d863abc2328f089d8709c476b861329213abe52d85ab0fa23b0c0c68eae9d8701bc52d80231d4a169c3e8844d01361e9c907842f0a6e3aba752c04314b63b1c2d58ea505c63bf2752ca5b1d4a3b5c0218ec70b56004400782d11dc60cfc15f8ebf8b7a09aa753c47b13653a9652d8ea51e12010c76385ab0fa2113401182711d4e3abe2378f149d4f03cc0c6853727c612dc42487a69d4b11943e84e9b8f5648da52dc5ab0fa21134021866309b6119423782e901e63afc761818d0a6e12dc426886b0ae516ae0208eaf00823ac433180431d32174410a87d107be1134007800d078e11942378ea71d5a01bc29b84d3291a296c2178835109a16ac25885e10bce13cc2068ea494b718143058e9b04d60cfca4b47d18082296c3e88eb0954f12d4003839a8fa3010c0208e990bae0f8c55384d31d5a1f4474d8f0529193aae30994328fa301042668eab08223a9475785e70cc6010c74c85d1042a008c1e3827128f61f42a41c3b3071951ee02080431d32134c75685d70c0a18d439a948c954f010c0208e990022520c74d8271292a51ec55380410bae18d439a845f1d5951ee2de860f0c221834753948f28f6129c2ac817f293151ee7568bef17d60b4c16f8e9d1d3e0af417e947b0ed5526615f949785a63a72a47c4a70ab6523aa4ac0430082523474c54838086010474c85d7001e129c30994831d4e1124a4686131e0a4e941355491867e09aaa41c04300823a642eb9483291b0b947505483883e129ca4087231e0a1544a468eac9e0b1cd4a404a5b80863c141748a5b05ce3aea52dc04305d2175c52d94831d7e1cd4a408eb50c16160c0218ebf00de136c33180f30a6a12dc426883508a610baa45c6c10a49520e30882e729063aea52dc04305d22fd426d85d7001e129c761818d29165244a4a84491402117c52d54959d86129c75f853708b22deca49c6fd0aa1524676184a70c1e184475f948f8aa2523629b845916f5522e76184a708be18d430786111d7e1544a44c53716f552063098634a8fb184c318545585061fa2782c5d707c6010c01184a71d8e3c5c2e69481099e499478984111e0a179ca3e94850fa61f54907887f28aa50cea1985fca8ab181430986111dae3c24036845328a951f6138947d0c263b5aa40c0431d8e175c0079480a90f1acc2e254858b9a4772a40d4810c26184476b8f0904e2114c5535481a9020b8c77e8aa708be3c54a41c7350c69520613a827128fa18d477e8ed71e2a09ac0c6845f070e296aa3fc611088d51f613a86350e6a3bf2a3dc72d0b0551e630e8448a8ef1bf43b554758b06162ca39c1750ab151c629986ab0a5951be2f4804d046551b61c382bea8d7179c02783f290a7179c42954698bd24dd2a33c5e70bfd51963ee878ca71f1adc9c75463883a101a747c02f00523a3a72ec0391cba049aa30cc4b05964f8462a4b0996121b329fbc3a1073e4fdaa2fc0a90c654fbe3988694992f4fbc55a8257192d1e563ca880aa8b71b6c934532384064c8a64bd45b27c2325c1748d98a8b74f8416982d119a1514e3989420a89b03d4a26544f8ba600dc8ee544d8cd212da9f7cab504ae4fbc65182d11ae94fbe55a825727dd512e0a88064a843175423694198c2218d29f7c2e30596325a9ecc72f19cb175434c4ce18baa4f62584c81511452ad612b8ce127de2ad464482cd19d12b9e1998adb8d7617fa55ac25719da30f455a93ef19d2339467083a3073e0b3c68b93dd1a0a2b6c58482a906b62b9a584cced19d20b3c68b93dd1a0a2b6c67483a1073e2c241b78a8695b700e426584dd15b54ff623593fca7df095c6708c3d07420e7c1c6838b036a322439882d51a2d33fe2d78dd2963b03f49ed4adb99fe)))) (q (q (ReplayFast.packedGroup 6 0x396c1e38421199e01041f28125024603bc07d81b51b2e320410d8c2f004a20ec73484111c5e039402780630f361e24037806d09ed20ee41d8e75185e10846678445024606d464094b11cb607e40f384c901da20f607289ba8e27165c5d144218e26108241dc4450842165439985870372333c389c3eb1cd2054461743eb888a10842cb852f185e1b6c0a78dc4829b1114a588e5b0b2a0534a4a84d1199e39d4a5083eb1a2a1114a588e5b029a132c73485970a5e1b6c16b8dc487d711140a6949527ca333a0a6c44507d6053401a803729ba333a1f5c5c70ba634541258dc507d6365c16393e7199d0fae22281e703de19c434c93d927d61cc46f881c3298505360a683d907d6206231fc611089513de4e98e46890301442f583f287d711142cb84210a5e1b6c6e294b11cb60f1c0fa87610b2a16645d28ba3172a250c25784ad07d638bc958831106322bea1f5c5950b320fb41f5878910e601ac21286050896391a0a6c3d910461eb440c83d1088a52c472d83c708422f8c3b281f90b2e16342ca85991cd22e945d18b95128604c425784ad09ea030c71792b109ee333c0a68a170b6e178443984230c7e391c2408a150886112c41e8d6b05261134035807b0f9a2b74640816904aa026a27bc7610ea6165c2108e69272a2eac3738599172a1114a588e5b078e250c40c8595174a2e8c25780c309ee13d440f886d10461eb409181830e261c3441d872f1ce920ee29b85791c8e1d2e22694908e27111421081230b32165c71792b1172a16545d294b11cb62f8c3b281f90b1a2eb437789ab1cea14dc7238a1505262b743208481107a20ec40a874b27161c4c59d83b31be126ae0c185950b0606dc0dc844d08d232046f88e4700de0df404d44458b2a3a04222844d1356384ca488e4708aa115c73a8c810b0a06dca608cce9357111422689b71902114ca488e46888b111470989ab136f00f42eb93f09357111470989ab1c8e031e23280c6935730bc64084451c2626dc0fc81e701da039450d89cf1cea11bc4d552358b2e16542609299002e16e492b49cf8ab614dc4e78e5a943716544df49cf9cea32040f381ef296e333c0df818d12ed26de74089b7199e13b4a5c8e74936f3a04a5b8e5b09a6531473a49b58b2e16542cc89b5095226da222ce81139e111401a8ccf00623204740949f1b8a0b6ca6d9234888b3a0422282e905c234541258dc493a728546b544458842165c22286bb25364e547344445999e3a0450d8663297e173c1ed881f110a208c3d6868b13a6111291ac2c905be48d2222cccf0e1a39d42228e8129763714a6f94e18306048aa6fc70d08ea11a46408e4700de026c1be8df1076606e41ca49d38b2a166429b85671c8e2854a48846d0c22112c6b58c8100d6274c04d4a1b9d02165c2ca8e5b079e49446cb82d514351f2642b87c8939f13bc26b89cf199d53769f28d14a9b706d46f854358b5a50d2a60c2e9298153662ca872f08ea160aa6bc47323fd5356072847b136d299604481e703de1654085818d037e14dc26a8a64a98b11bca5954bf8b2a2e92a3dc58528f606f2a5cc5970b2a13bc26d8e131cb652d690380110981289e2dc82bc943b010c8fc4a1ba96e333a50bc5970b3239a4a3194be942b16542cc80850c3a112a4eac671057d274e13894b893a3118c063496781ca25da45fc7330b0d1086a5a81f903ce165445f8e5b084232040768c2f01ca259c2548964917f4a642cb94b7199e19bc74084c305aa365a210c42108ea22fa4e7d4b71cb51086210870d117e11162ca8582818f16542cc84450886003c2d7920c8187030c0638788884322fc21089cf145a160409149cf8b2a2894a488e47084252d42cc94b713a212a472d44218b2a166466789d32922391c4e78a271436108450a49cf999e274ca488e47117e16542cc872f0e6a3a044e793391c2613bc50e89d19416108450b49cf9be2333c0f381ef0b2a166464081bd0316273c4ea842113a1274e45f846f08ea384c6408a2d0b021cd4a4a8df10316274a45fc8bf1cea1654a628a24a9a74bd438c54d183ce07bc9f393eb037d52f62ee926ca8670cfc1c648bf945a52f4a1988bf199e39d41688d972996396c26a8a1ea997165c2ca94a4917f22fc09154c9867e0e2a45fd4b9117e365ca6482d30e623a0245fd4c9070e03ec15f88bf0ce2532aa67c46107b5532e73a8e811cb6134c50f54c983ce07bc6f894c92996070c01c93eb1a2a0b2c6cb94cd81f60492a65c123299337c473a81e703de333c0e0818f13ad52f6a5e8e811b8a0b84a5d8ccea98b157c50f54bd9b8a39d4a6294bd1a2a0b5c16e82c51be2333c6cb81b50ce203ec64082bf067e35ac13889e2a97b39d4a628dc50bba4f94a5e54c78ce21a62a62c9d7298a34542ee926d190206349838ccea98b371416e8123199d530e16c82c305ae333c91acd97246a3452a60d3eb1a2952fe27a8e2ea97b079c0f78ccf037e49b4a5e530b81924c2aa5ec2dd1a2952ee16f94b9a7ce3452a5ac597144552866f8872f294152ce2eb92c0a93f00dca195267a4ce047242fc85f1035491606486412489525627784d91d0252c472d543384963452a0ac779075549f635d859724f9319664085cb282a31d4a4f94b3286652541ec8823103621fc3d28c810b2e16645f494b52562526463254b597d232042cb8599188a) (q (ReplayFast.packedGroup 6 0x104471a80ed186a20f623d80e5136920e625683ed1b2e0382388d4b70ea61d842ca86df0e2220e429b84c9174d20e673087c189be2eaa388c5951cde3944269883c830f0fb425680e1296e52740c3442381ca268a0c3c595030e39bc73084c916e9061e0a686c11ca2134c6cb40e1a96e38e472684d3011207e40f38c8080130fb4256814d084652dc00483c10b9600c4230818701c238e472684d10cc60f6c40c847f10e608549f38cfc88ff165c2cc85e90bce34c49588e1c81c31184018814d0b960f04a5b85970b1a1664037883917be39843e084e9113e038440c8823103620948fd920f0f4a1eb443f842f085a038c29d847f1c464ac469a85e9009a51a411993a90bfe17f4350863d025e1afc257447f8bce013c23f87109073118401884d1135220c41ed47c1a96e307a0c4c6bb2795061e1f684ad084600240a694b70b3e062471c8e6100de181c3048c1f296e03940c34711873617fc03286bd0d7e4c149cd418788c213a407080310b960f6c41187ad01c6206c43f8bdf0b1a02540c3927f287a1af435f804b239903862e5804901c106261f684ad08461c4400440e181c250f2071c4610062062407180948e2311842688089142d1c3e3e088b88b4f169c2cf8aa6801352dc28d814d0b2e380470c8e050b92198c269870f0d7614c443d87110a6e0f144d4883710721e4c3e78009096d21ee2cb85990bd2179c43ccd2b256237ea388cbd7029a1af435f84d30a6e198c22c8711109a21ac34285708e23181c2c6860910f6216429b84b1096e04d49d3470f9c3252dc70284d30cc605342e48bd70a3616346118d7d27ce33c410a870f0b3e182c6a98711240a224a388c68b0e1a1c5416f8dd11b4e0cfca41470f89a614dc33185c9078a26a441b8839110a1e4c3e7868b096212dc2f185e50bce1c3c388813510f1308e1698a1ba7ce33c2211c3ed095a05343a987610dbe108c7008e191c121b0426f8a1b0a6e52dc7024a1b8b2a2e9a257c53d0a764732211c761095a1d4c36f83ed029a172c0188a1b299e206441284af08461b046b08c23009a0394a1e4d61829a333c71e88531845333e2cb85991a724ac471244af829a39bc01885cb1436533c72688230f4a1d843a986df0846333c25785b91ac20fa420c927d1c6230d26b0c5970b32518c71a4ccf8b2a39845bac5371749286e27484dd1cdd274e2cb85991a864ac471a44238846393473784dd296e1654730883d8a6e2e9a257c5970b2a52ba211c4e917550fb625683ed004a30a21f6ce7b296e395c331814d0b923904037883d13a652cc70684d708ae165c2ca859916f22dec5ba83db095e108c1f68818907b39eca5b8e571c8202240fc81e70b32286c70680410bae0f9441e8e65082203b4667483d899a20f250dc08907a211da4e9c21527ce343a4bdc5970b3217a42f389799a764ac471444ad811205344bd89d3143635847068477095924d63988dec87db483c1e283ed085912b622b8031029a172ca588e5700de0f142cb85950b3237145bc8b7b16ea24d41ed84ad095e108c40c83ed8f1221cc02383ed12f137166e284572962395c2cb8595155612a45544dc5a7ca343c13882751ace37b42ea8e469ac3286c03794b10eb611646b58dc50b9600c46f88e1307ae208c3d685d51c5e026c9f28d0304e209d46b08de11c8f1cc4a404e2f8b2a15845c24e1388b22df26f8c4d1291d371622c94b10b2a381429b8b849ad7022423b4d158c2618ba50dd4b1011238e47208e0108c2134450bc47716f9274ea5889d31ad6285c72b883d011207e42cb81e70b2a03b461480e51a2a26fa41ec08903f2079c076883d1851285e8ff844d296202240fc81e7142e286c076883d183d286e037808903f2165c0f385991b8a11ec71192b11a6a03b460f804d004a03940318a1b0f3e15843d480949b8b079c0f785950b322e6c2b0855f14c62e8439881c2942f14dc6cb84c9142e03946114a178112285a6cbc537297d35ae04481f903ce38e471e8e4109923206076883d1835274e04494b103f2079c0768c811c72306c4e980e51376165c68ac4a91379320604481f903ce03b42ed804107ca1044a5885991902395c667cc29128638a2640c08903f2079c07685db00820f9420894b10b32274c29b8c2f983e512471149d3939e02240fc81e701da16544e98be3811a26fa4e9c08903f2079c07681ef0b2a286c4e981c314d9274e2ed81f50ec2165439886950d321b6c338830f144a2c0418c80e5180525eea58808903f2079c0f78595199232dc0df8cbd0a6e274c5f18bef01da03944bd4be3996e3324a588cbd0a6e02240468a1783f2079c2ca80ed137d274e29b89cf8b2a2afa4d9c02f23b926ae29b944c92f3178492b8e28907719c427bc0fb057d11169f28cfc8843376c1658d311b62361c17c91ea87cf11a4a48414d87ce39a427b814d1c261114a588e5b03ce07bc2ca883b1cea10842648ccf174a47fc29b8e470246119c0e1483b89ee11140a68e1308de0fae9f981e703de16548ff94ac87cf11140a68e130bb652c472d81f90b2e079c2cc852d08220fac6178e2f199e010441d8e7527e60f9c64080ed1c8e250e072847b136a26ca41dc14d1c2626dc2ad8445185e13dc6f894b11cb607e42cb81e703de165464081c301da03940c8897912f612a44bb44f7888a053470985db2962) (ReplayFast.packedGroup 6 0x2da23c5c0390eb607bc07d883b004201e43c583549ac3306c1f58009084600e494d86db024604940da80fb192b325416282d71aed32566d082cb1ae5306e1f594b7001201048ff846529ae31ac6378c1b192a4a6a6a9c7a5105d325636d8c53024a0b1407d8c4e9877134422a94889847113c7204c1b98ea13246cb4adb9cae115471c442398ca317a1f5c6bd0012053461d8c8d18360fac0a684230d7a32340048c3b0b9a306c4db8cad006e354c40d887f15b50fae2ca8c25196e26dc65685cd006e354c40c8849184611d46648c910cde19c465e83eb193132462ea8696984717344db8cad006e354c40d887f10461f642ea8423192219846118c9524fe477435d826f24d6329a6a9c595184a32dc1eb845529b233226a6c5d7190132462ca8c25196e0f142e682150846206440d887310fe182c6118c94983733540048c3b029a1af46468c1b136e32b2611c5cd08463aaa60dcc1b0b2a309465b83c50b9a08542118037089e0f5c40c88730c0a182c64a807904d60b4c1728c231931320601e83e4985f16542cc84672491308e19f8ca69837165c2ca86630cca32f4a528c9897f710441f24bdf98ca531462f4bd786462f1e0ac921307591af600493e727d630ea256c2a10c5d0fae29b84d1289900262ca859900121af4a48861108ca112c0078bc7095a0fac9f38bf487d70394a48859908ca11340a6859707d64f9c67883d71032208c40d88250f4a21fca0d806319ee01349588cd8978f4ca46464ba78ace2e925bad33d24fd2a9e1228d2e9437092c6e048ab809a22aa45fc2a504920a4a35ec02f029a17340048a150b2a1664a488611089a1194225806b0d7a09c464a8d5307ae208c3d688bf030602540728bfa942f17544dac731298d22fe2ca85990c22112c3e0c01b001e049a35ec00929221134017814d0b9a1af441183d70f811af601786bd02991f062ca80090b321844225806b29221194017814d0b9a3a6c43d844d005e173404b87c11b5247723e0c5990e1f1264559448188f61202304c1830b0d10be0dc8595117d0386020809b8bbe47e2004c0e10012531404d84ad27ce1654a5186090e1e52dc681814d298a0fac675827319be1f042178d1b103e135c3318885136a0df434549b58d761b0494d8d088f83184c3ad81ef0e5e17541f6862f06a60a64133470f8c120534a6283eb0eb607bc2ca827104ea1f0439785d507da1c3c2c3844d03720f5c6a683531036184c44b887f0c5e349c32a88398bd217f23e0c2750c120534a6283eb296e165421787c1294637da3e0c14d0f8220e44d4c1b90e6a224e1d983949073206c43f85970b3220e49e58dd72562349c2f4927e90731aec360929b1bcd1f0638882df1b411c462ca94a28c1353142ca860919e209d4a518dd08c13089450d43eb8b9a182204dc00901c253140a683eb095a026c304c5cb0b9233c49f28e18895b00c40128c0e8137002407083eb0c12208c9f387ad01365314a5b84ac888b184c135409b8b2a1cbc3878587089a060c04d806f08891c3e2ca87108c135314a5b85950c121134387842f0e231cbc2c1470f88a63802304c3eb298a02240a681f90ea6079c3b083d719e24f941258e190dc2369c60780ed0d8603944c543eb87d65314a5b814d0b2a173401786090e5e160c2c3844d03721c3c41183d71afa0b2c6e8470f805e1af62e6941c8c1300bc0a685cd298a182435e8e188c1300bc0a685cd0c121af691c842e8c130faca6282d31af910be304842f1c72135c726460988ba0f6a303c5e90bce16a666c92b119ed0fae1f694cb298a0fac9f384ad99e2346c68184d7156d0fae1f694c507d50fb633893d887d705342e6802f23ba1f5c41083eb07da10bc6d882df1c990fb670c82df1b4d0fae2e6802f23ba1f5c41094cb04920fac1f6442f88ae0f5a1f6ce391c02306c72683c709ae227a1f5c5cd005e47743eb87ab0fa647ec10a94cb078a0fac70c8e0510f6303c695866310e651a430582ef1aa64d7c19f82e51ba10fae037845729c2026a0c3d34107ad04ce0f381ef0b2a51ea071c59507d61ccc2c140e1996e002404481f903ce03846568bef08de03b40728453136103860048cb700de053422b80310b960f5c41187ad0b2a03842c38183012a03945f740e18b9600c41eb881b10fe108c2ff86bb0e5e3354360929b198500260a685970b1a16642568009199232dc5e38cd5078a01bc22c85c901c232b401884e9299e2064411881b23f6483c3d287ad10fe061c28d842307da10bc2d486070c121c4465892b119222fbc02680e30f1249fc032823502661af436186bf0e1e0562388ccd5199232b427485c90062533c40c920f08b201bc1f6847b08550fb62cb85950a6e32f41e7925107da3262211c5970b3217a42f38c91256232c21f6c2c905a6327c1258c8c830f33546648cad09d205343a9876119861b7c3608baa81c333540a687530ec2038466186df0d821f02070c0e1197a14dc04481f903ce16540c38bef01da108a0c3c08903f2079c2ca8599082232c45f780ed29a903861e4806f078a165c2ca925119324a64260821b0b7203bc00b925717de32c4012847b009e1e34413946a801312b404481f903ce16641f68009296e03840c38711134610440768c2f095a0fb400480e1030e1c444d1883909a6224a4d1c5970a59224e04481f903ce))) (q (ReplayFast.packedGroup 6 0x1af43e685c70c0e14e4553460788fe16a43e685cb0c0e010c2e489d30b8e1af44db920d10b6481c6c584651c523874a588a651d011f363e68d2f08fe09142d447cd88fe16a435e8c15246a3a041e387cd13a6177429c887b008621e243dc47f0b521af43e689d30bba14e491a8e81078e305442d88798c0e227c40d887f10f24a6c05d86bb24fd21e660a8ccf02a21074502485b982a0f942088ccf0f6f054450f4539a46a3a0429c84d9199e1edc30347cda46a3a0423f85a90d7a136c91a8e81078e1f3435d86c117b51f3633f847f0b52305405d87530ec22eac36f85ff1102208444f86070f93177c3dbc04317f516a62cb85990b5111fe23f8c5e8f670e1c39b46078b2e166443c45a5836a47f22d1c411134514fea23840881c711bc071447f88fe333c17482dd13a6365c6d6447f8b2e166429c82dd1b5a11fc17193048a73139c267933c88ff11fc17489d288ff0b4475585cd017619c423f85ff0d7649aa23fcc1502a200a41688eab29963a0407983b311021edc08e818307cf1cc41ca41478e6218ba05dc5e90bce30542f385e90bc202ec75581471a5e495c00683e705aa0b444e9822b0c0d0f9e2f085e90bce051c6979257002e02ec75580090d7a0fac6c58607059637c20a3c5e90bce02ec75581471b5a165c2cc92b1048e181c16882cb00120fac6eb8d8b029706d40914147858a0b1c9ad40bb8176481428d85e70bd21d4c3b081471b5a1b9c0ab86c71441051e2f385e9028e052c4e982e90496181a0a5c0bb028e17a42f394cb1d0203cc0a892050bc219c40a582e30c0e52f40138d8b0316047412387b31a5e1e74734414b8bd2179ca658e81028e03cc05d8151004e168c2d285e10b2e166471292b124ae39a40a58d27008e005c3cd8d8b0f120afc036833f1a39052e2f485e729963a0407980bb02a2009c90285a30b4a17842cb85992562495c7348d27008e005c3cd87a50f120afc411833f113e347443d8073185e11fa0a3c5e70bd200241f58d5d1b1502ee2f385e91b02274c05d80090d7a0fac6c5860700720b4c1728eab01f6047c0da8df11bad02ee2f385e91b02274c6678dfb10f600ac5e685e50b3616842c684ef05aa0f6440c882310921ee43d28eab29963a0405d80f30f9102ee2f485e71b02274c16a8eab29963a046678dfb10f600ac2cd84ef07b2206442485a1021a12dc0a585e70bd2333c6fd887b1b02274c277810d01762f340a3858d0bca1684015859b07b2206442482d51d56532c74084b509fa216c3e685390a7e25ec1f3847e9d57165c2cc8eaa817700ac2cd83d91032168c2d280490f1202eca1e4d818bce17a46678d971b011f2625a84b7023a05a403480650402012c02487c909f936062f385e903ea165c3b085991b5a4e6c4e993a90d7a0fac30382c51b024ac418893cba3d634829d4c5e70bd236b40a785e70bd24e6c4e98ccf1bf621eca588e8109b2287a6fdc5e70bd217849d38dfb1b5a4e6c4e985db1b020b7450e86069b03179c2f480090d7a0fac6c58607058a0b5c6c08b4b1bad4e6e16f82e126b537ee6fd85e1274e179c2f493a913a61b6c2ed86970ce23604168939aa753179c2f482e927374e6c30353a78b2e16642088406a737091c697533da67a274a5edd29b199d2f362cb859917b64ac45e6535b8d7a181a99ed4b11d014c166eb92b11a4d49f60db8122a40b179c2f4920513a652c493e8e81099621ea902c5e70bd2133427392051d0149f62f385e929623a0426784c9001225ec9f98d8aa40b52dc1f54eab9b024ac46904e818b2e166469a92b11c4539d602192069cd3495c0238064982b165c2cc8c1525622fda72dc7530b2e1d84723c6e10a5d38961248d2e9be3165c2cc92b10f2e349a6d6c5970b3236b49588d2298bf317c21089d30d7a37c435e8e2513a537c62cb8599256237c467b4e259c4a33626fdcc5f08421af40a685e90bce181c4e98dfb1c4b0b4c6904e13a96e34d26fdc14d0b2e166495885e71be30b4c6c04d8b8b2e1664a4b4c65a3f61e6a62fc3eb01f600246ae8c652712317a6aec0fb183700e409246078b2e1664303442187d61af4004814d0b2a52dc2108d0318823094a6b94d919fa33c468785cb08aa13441e9881923f621244d58ce3107647ac60d82f919b217a46ae875b03de4e046f883549ac301e41344d5da3d60be466c82ef1bf5306e1f591eb0ce220ec00486bd18821d6c0fa81ef0ec20c4456d835517bf184c2184adb8baa3622210c3eb029a108456d94d917be370416282d71b262d2c6f64bdfa9ae53647068037296e395c2e68d971cca132c1ec881923f637c4a6c897b0eb607bc6f682cb1b2620ec8f5835505de0be4309807904d237ec69d4adb87d600245ef8c7a884305342e683eb0012165460d8423184a2b6c6b0847f1c0200dc26883d91032208c40d91fb0fb221fc6c58db11be210846ed82cb23ba361c13791eb1aba0bbc30980791bf609a26c5c47f0b9a0b1416b85ff1b0e376c35d935a95b71654612855b029a1734a5b87530ec2381456d803707ae20648fd8da91c261b9c6db82c505ae362c9ad8de09c2705346f894b70eb607bc6f082cb1b1620ec8f5835505de0be430980791a6a09a42f48dfb84fa08c26f8c7311b8b06d44494da9a96e365c6db82c505ae362c5a58de09b2f1b6c94d4d618a6e306c2ca8d61083a) (q (ReplayFast.packedGroup 6 0x29960f481e1037d297e3b3875f0b2e050428b89fd80aa07ea4e5c23d0621268e4d18fef05963f124d1c2e3059a418a4bdc125037d259e10580cd03f524ae27484ef207124a62f4823290f321e416982d1204521e67f682e9224120f641e912f05d23fc241ec2d305a240f2404d30d057d1fee2cc80d103f51f3610381588f73087c1e585f524811ede22a8537135615dc435884c8f1716445d947138e26046c08989fc8e27272c08c8a488cd33b0476f82cb1ded181e515851f1765169e30e80850b0215fc22445a58c92171229cc07904d513d63bd86de88e308341df44278bbe4a7a114c2e905aa338a016c1e703de165401682292962109c2388c751ca2002408580e3037e39940c684f50a72524471e45398a6e116452f44f58012399453284651c7911c611494b108e213d40718e5689eb13d428ec10b084113d623f802d09ea0fa42cb83eb048e106c5ac447188fe11c426484f50e2511c621394b118de0024123847087cf0ecc1f344718f6e307a213c9b704531084123802d08fe0fa420c8b5c805b1084213802d0baa08a467882e31ba21cc416e82d11b4e35f436d844b8ce21a4a213c4210452091c23f8133084e11ec0638cfd05ba09246d844278b322e52114c245026500b6114802d084e1af422582d91811109e114802d08420b741cdc2d919d508a6016842704520e6c210844b805611fc2e58247288250a21cdcbe917ea0b740044229805a0c54225842708fe172c05d86bd048e00d407983d91046206c3dc87a510fe50a42ff8be90d7649a443c818d064e0472016c4270b9602ec01680371b2e314c004824707b20b8c411881b1b421f6443f82290bfa352432a81898baa184c0a3402d884e172c0168c410d7a091c01a8188805b002412380bb0b960024016839a8897109ca58813318de11c4004802d08fe172c12383d910461e940169429183d109ea588133084e112c28e824505ba340a28ec427026652c4238c2491b6d112e35e83eb296e36a46814427884211c401a847f0b96091c1ec881b10fe207c43680bb0b2a17fc2fe86bb0caa30942ea84f1084e19c4349870d0e5e112c17194991811112e67e8d0f089614dc22a857689e3175493587310b7a18ba238c6bd006a172c123818987b2206c43f80bb0311112e687818f19d5109e2138ce305c635da213c2d1059a33aa1cdc3d9103621fc0c4d49d0bfd04ce1cd8d3902660fac0048c450d7a336401c81891a860b4c1728d210b4a349a0c4c1f50ec2365c6918311058a4f2a099c24708fe04cc69584f10b960f6440d887f073634e40c4929a8267109c69a8247021611fc2ca8599089634c423d8b930a6e34ec4db813288972fdc08581f903ce07bc4e88c2f1a7606fc62280ed031a259a213c247073634e423f81f50b2e1d842ca8599079e129c928831329624a642608e5b0b7a006c18a844b1a6211ec5c88af70d4a04e43fd84fa873711fc213839b1a5611c42cb859900120fac62294b7185e34d469884f508f62d521cdc42708fe02ec2e584f10a3a002435e83eb188a336410a8e130786165c27a84cb125224ac1ec8819104a21242d3839b10e6011c33186691a861e2c690451d884e11c623f8597048e11c469a84f516b111c62cb859508e113c601a80370d7a3362238c3cf24a252c469082d51a85109e213847f07d2146c2094427884e26dc622442788e234c423f8009048e109a099c46f026511c623f851b07d211c44e8841288e311fc1f4851b09e23114238800889e330bc209447188fe146c1f482470826042c69d81e703de30bc62281bf031a299a213c59908f62e52123c427048e11c4a5882e305ba13c47028da7099e365c70444f1a962139427584d91ca2395c6f0945b1b6d11c6123842708e20ba470c4471848e109c08585970b2a13bc95183cf24a2268a123c42708e2091c67884ef1a35091e278851d09de091c6a1451d848e34aa278c4f11c32139c72d8e0889e313bc2728e5b1cdd11c6278842708fe52c47028d031a6a172c01a84e51ca2091c6db8471183d13c6213847f09b2133c70483e90b2e12ae20b852c88e34a6c0a786bb2519109e2eb847f0b2e165429c87cd08e252d42138c1f09b6038c61a44278216472c4e883d103f2079c2138c4119fa181c6814427809e156c1e180bb042a173408c8e31251a1e6c3d286bb104a220ca35839b0bfa147434f877505d20b8c16e810f0d9a1e24450880909e212ac43984271c9a49a46ed47cd907a25ec55387cd09aa340c60f8029009e2f34032814f1b2e36da5e6c79b104a51ac23d80c71c711f3641e8aa7017616546878e57185217340278bcd0f361e94412888328d60e6c2fe84a9092a1f345c24bcd9b2e21e2553caa71cf6136c72b4aa789da1354730497b8792165c2ca9251296225ec27689d39a36268e1688d9c92f7343c73d897585a6364a41ec83d296225d473d84e71cc925d627684e11cdd20f641e887b89c21354728483d9cae133c7324539a53e11fc29c883c90f33704614885b804e50a241ec83d10b6139c73a8d3b1cca091c72d485b8086481c73d483d8ea6165c3b084ed09c2350c73782471c8d14e602194b10a72481c3e6c1f903ce30a472b89b708ca31ec720860781da20f229cd4b1021607e40f381ef0b32156c26a8c1f136e11940768c6f037e38e423d80e5031a25d223fc47f0b52) (ReplayFast.packedGroup 6 0x7c4076554593ba045454f5543aa86116c228916aaa8745ec2279170aa83081c10189d6aa7f54fc1b08379148154fe592835f14e50656378816703294e5e3ac8177272e0d5a0cac1950e3954f69cb82c0a737175422548b98bda4e6a403d4730b051ff61cc86a106360aa445c87fd100e2e4c0e8833aaa770dfc4ce52c58ada4b12a9cd2a50b8954de1fb85188f3b04ac096879caa6b066441e926b10f154ce24b8b9caa63533ca7f8696a93f1834316499b9fea4424168906a93234e5c010498d8c920fdca4f496d820e13124aec96d12ba0ca4190898c92db266c4b6831d132125fe1b9837112fd54be202805c9cb707fc0898e5aaa5b0744990552b96da148c5ae552987f601723e3c7590ebe1f1a8edc7670eca1d7c18981fb23b64e5e3b3876501fe4e5aa93ca4b16160db45a455258bae105aa91cbbd145214845d8552189fe105aa8fc5ed081d54761fb852eaa3747eca3455198ce20af2a8bc0d1091954563bb8b449613125453140cd819a017234fc69f1611432e027804d2195544e5d99392a9ff16b4a7f5511859a443aa87d13f1fea0b54884550d940e0ca45b6550b93960ad2a47cd25291d54262f490caaa0f27fc0ff8a4aaa0b172c54d4b718ef22dc2a81cb4516721254599550181f6473aa7fc5af0ca5536e2b7856717094c86101837129b64c840c9526f8ce249baa7ec07700ea07eaa7dc00d001e0372a7cc10306820ae2a7bc055081553d630b8268a9e70aa45c654f1833a02d2a77c2bf062553b600f85c3098953ae0068015016953a60a194970625539e30b826690b3216440947998f3251baa51c523064e528aa72c5232945538e3ac875108ea1cdaa70c2230625537e1b89260a9bb03ec9ed54db84060dc41d654d7897619f2a6ad2d10b09533e2dc85bd0ca54256089837103fe42541d654c7822a081c1bc856d10e2425640788130f7a1f1484a54c3825e1a8490f54c18d26475aa5fc17b04d15226a5f831296130ca49c5868516112b0e5619489156d52fe0f48356a9770fdc28854b98c1a18baa5ac21f04460c32a57c6171ac1425684a8158a95b1834318515b8052456c69e45a58c9a1692a50c14329424e3a5e3c323040e2f1aa51c1190d0e487aa50c67b0625527ea4b938ea93b08dc197933c978f044c1b88bc69a4b0f3c1e5851094fb29f4692549784460f3c33d85c491c3237c47085c49217242448585c4920b240448285c4a92b069405a4e1385ce429a4f0c2d520c5272670989e102362722a47c6370a2d522629189e2a90719bc34b547b801a090aa31c57b0aad4db603e826896e74a3c2ac4b6396e61a1c5b14b8f8d0e2e3a3e3c55903d214620cac7c7032922d645a936c8f9720043e55461913a2254a0e415f8126057aa0ec68528395136192832713b551262bf92d4a43f487c3665447867e099aa20c08f146150a600d801701b9419e0a1831289f704e427d4e138226384a7dfc32d0dc120f641e8fbf20ce42aa935c04f279a354e6a980628333066493547bb8d0a1dbc3dd87bf112a2284a0ec7190e7e1b32833c2d505d2419a770c385057d3b1676282d31dc11fee10587fa92f7006c0b8897aa81307a4189479d80c61e363ce878ca7e7155c2a88179251d4fc690987cca7b31a7c27e53cb825e05629dbc55d16853efe41e8fc890f321e47df53b3a562105a0afc11302bd4ea60278e3d28a14e863b387650ebe0c4c1a481fa8d9f1a8419086cea7370fdc329534ba69605629cbc10303f54d760bf817709894d6e0148d3d009e456a99ec14306214c16a0487d28fa300dc3e84eab9d562b0a977c10323b53a6e08084c48fa348e468e41cb805e3a6ca0f419b82d24d3c9b64199844a1f4475882d11dc5057e0cc81c90335056e0af81cb02b542560e881949407280c593832916a1418616a8fb49f7f42547df82d520c13a9603b8ea4a5c705fc1ab52d7a49e01a2967c04d15354a7e2f4946f0fb71f6c2fe526b8fa23b1a734c777040e39a2928c17f02ea0e4a902c0590a0e10328edc341057d47363cd8062a1934074495903c9fe31f6c11a4fed8d4204bc8e64eab8a422af2752c1a3015938be01c8e2e9d1f01dc0d180b49d03013ca1e4aa395460ca45474e69a72e4edc1d64e65863e276272dc15903a2064a723c1bb016538f694480629c63013c54d4ab995761a1455c4e2f836a047c712c01b0159387611b83109c27046451a409d8db614ca04cc09d0006026254dc02b00c62a36927886e851f0a3c3294a8395060dcc1ad8a8c95072a0c1b38a9a9bf706dc72e4ac78d121a1c5634c6580560134a378c6500c537c610581bc9ba33a941eb4dad851e099a3c7c3c10f1d0ad62e082b497b71abc5ed4da984ae51823dbc4d10f6d362e02b91da9b031c249714c1589c63052303d2a90c0d051e2ea81469a93172c86446e987421ba268ec5d31a39272e09f89ca9a870dd49614d3d8052521269cc56b1c5d34d601b8e8e9a631abc9d94d2f86da4e8221cc57d087134ae10192d69a4f15ec9674d238afa4bba44fc3c1113d348608586bc940316545004133826634f268ec03707ad33661118221199f0e3462fc39502e60d5a622c5cb10dd307e27283d8982b173c1ec4bf78a8611225edc5c30b8218dc01083ff0a2d2f3621b80d509192ece35b935c97271a8417a4b5582ea155257bc2dd05c23b1a553c0590811))))) (q (q (q (ReplayFast.packedGroup 6 0x9246a04d9b9cfe20fc41283ef1c66211c3d2803f19a630cc01387d11c2e0134031806501ca05446428e6d1adf10446a643ef8b2616441f747d1807e334c01a95e91ade372401f8cd30fa2397c40c91fb1cfe092c68c8c33007e334c1688d9b2452092417794691a8135be01f8cd3006a39fc2e583d705ba34646b78c32abdf13fc5ac55ed80de10aaaf4c3d70b9639fa3e8c03509b20f5490885758b1e164407984b2807f00fc70b85750fa2392caf4883f0b2626dc642849f01ca30caaf5c473016557a62c9858f241e10ac03795e7936e3212a9cc591082230cc9e68e329beb0f241ee95388fa300fc70b80410bae11949064575889a00fca598e16807f00fc68c8c330ba637d43e895c701be03942ba8c84abcb06d4ac455c78b26571a6fac44f1c96117422d8c851cf200e46fa55c79a3a207424f42618b26571a01fcc330b26098401f8c8508ba579201fc2610b2600fcaf2c49f1082206c6228e7e807f00fc22d844f1cf2392c6fac1b724a5098606f80e5190a092c1308e7f1b9231146b7d439048a35022bac57504c3113422d8261016515d62e9802b0b1e0f5c40f886d1c5e37d41bd826f06fa35bc2ba92a104c306dc73c416b8bd251a419085fe80e31f8c038826102d61e22af1c02500c550e62f4804d103250e48fd93748137010c04d52038c8e480c3f455e1a81e2d3aaefc68d0d1e1692aeec3a30d5a1daaa3cc08528f1575e02d95d6abb71aac37055d98026007405851d3a3a6090a7decfbd05d20b4c7f55441812251027b9cf4505a63dcaaebc5f5081557563598516a6e30d1c9b84fbd9f7a0b5482f55d3a61a0aea5b1cb632ba31a243428b60ab9f19dc339876aab9b1abc3b586770a31422e269908aa13f13a45c0c4d7213d2dfe5c0868516fd572e2f487daab93118462255c79a3a207424e44a5894a2076421881cab8b19b4335876a832f08041c0808d032d570e2ee8698ab831bfc1ab4dbd84120ddc1d74db99b7a36e40fd47c38f8620341d455bf8d521a9c2e255bda8e21b82addc6130a7156e63c092b70d4e1a3437055b78d5656d61fb8a4d03e212429ecc1310a424f62acec2a501b61944ace4493887e124a830c3f7267d41268309048ab67082c6f895b18e6a06faad7c77d0df61dac37e923aab5b314422e8da2ab571a3427a55a9a2164594169907480d306fc0448c9680cf1aac28b400180d2000403355a78a2e523c05191e8962717c43b54b05960a2c4a567c63b0c7a2b3aad2c4772b47175c1f255a18bbe0f928dfc4d109d246faacfc21f05255676247927705254bfe97f8312ab3708241d74b13965e0d6c58947f18d12157c25491bc8c83164c1ce86410fe20a02accc8211a39374e2ea8dd30c5d2006400848aab2f19bc25f51efa3de0dbc1ad8a86a3df47bc549558bab1646b2acac2930549564eac88a8f06e62a92ac8c36f06fa2cbaac6c6f103914e162d685b70c5d200620680550fc10cf61008381011a066a0e6c60f0c5d07261ae82510ef218f40e4827f039a074c9c241c98fda1fac400880b067a0724943402d805a0532a9fc3cb2b19549ea9f9526ab1f2dbc595837914ad307e0138c1e80bf009c02f4d8b81fe362a147c617051d54563ba9514a93b1ab4a4e54a18d6e52826d6c6171b5930560158c14a8931bf4a24533d8d6e4cf2698c13d1a6110e63828438a6ff0e1c9bf44af8b1e12ba755ceab13c556362f685c48c0f181c5d59395143d494e2359252aacb2a44ab28a32a9d353a49115213914e431427284cb206141468428f9104e243ca827d27708ed05760ae921307513d7e3ac875f0a3207a42aa4f5d8aca2e927a0cf5d1ebe41441398f4109ae3d227afc27504de3d7c26b8f669f2f136c7cb503f889e3cfa798cf3104e640fa7aecf5d209d562e8df84d920793d7613782751eb955ceac595731f95562e26b84ef1f85562603d846d01694ad69f9947f00364a3c95a5587825e04c457f428f8bde0a3aac2c495173d55065209540ab0753fca5643db89d20f6a506c07314193f361388fccab03133c27091bca05b139c26f84cd2059413e82782731e753d2e13a826f1e9543be7c6908104e243ba743c26f1d0d414682c904f09ae4142abfd2b528fd3c3e27484d11e1d3ad61398eb4aafb175ca56557b80da063404a4fc7a13e3f1c26d90a8aaf3173c85555779fee401426b8ffc8a1b14342ac5575aaea13bc26c915eaaeb453426d91449d4755d47518ea909ae3ac2abad57509de136478755759e06136c77f557389b24282ab8c831085955be8458fbd09b64242ab6cb670a3e281aab5c6492476545aab4cfc5029e41d205bc483016d4b5e437802b25ad26461118990aacf174c718496d8cf625b2aa0d5671495541e2b58b3a94fb5504a8349db94fa276a8ead1d516d5559e5858369152d2c265848a6e9ccb29f473289e4aacb0d7c1ba8a84960f0da458347658ece1d94ab1c1010981558608a8a22aabf081c5034e9b8ece1d9474d4aa395462772aaed02d09ae406aaadc04f2a0955662e992ceaaaf17340e55555aa56281aaa9c779076155462e987d0a3ab47545a74a89843e087412648899112196a520ca8914820d7451b554f88ea03b2aa6c1511fe9223e3bc865b111e4a1a544c37506be2a22954d3952552287aaa5c8b9082d072e13881caa97f4aaca5f9292aa9309c4851554783c2) (q (ReplayFast.packedGroup 6 0x9c48ee4cdd89be15ca603c48529ed224e02091fc8963163c2be8b6884c312c4130803f0bb233bc44982e51b9d224e2ec8cef09671cd41748cab05be06e425944b184c212c470845258306037c05944b184c2382c01f84b108be149462e485189a613b470193c7195514962ec852519dd171e01c95e48a4b0b4c17282e91af6373c5a58caa8963382c2c785910bb233bc2588e070d82137c292886110d615c42b9870d0e2a060c6e782df0967224c6d244b19c16176467785af0b8e164c2c7859119ba380c33184d309622144425884d0fb2210441a886b093e12742b8857301be19543868c070c66341c62e846d1a6612cc6ff4d07811a477266ece0b1a0e34b46d585b10b26164466e83ef1bf213fc5c884be99bb357c62e85930b1e20ac414886d108615cc24f818d19ba32aa6d5c5930b1e36ec27f8df907de20ac414886d108615c424e870d2861357e2368b7c9a5b341c6ff8d2d18ba11dc68c8dbb106613fc6abc82707de37e2696c5d919de34b469bc2e9195534ce29c92c7190934b66ff85b10b5e164c2c780fd278e13146fc92c707de14e44148d51106a01cc2154d078b62382c2d785930b1e13b4655929d278e37e41f78829108620d424f8cdd1bfe4b1c68c842b18ba01cc29c8d5099bb341c2368cdc9a0f037c6458cdd98ba324e0728c0c991701ec01c80b0980f164c2c78023000600bc2158c5d1bfe2236236843180f602c2130c03f111a09842184b9188662e42218c5c70bb210c422d8d0d006e2e5c42f8c071cc5217e2c884e30d82217c1ec4c078b8e00dc40e8e550b624f1c1748cc6972f00dc71385e707de20943c744318bb216bc2e385930b1e322c40c882523f6483c1f78c07083e34642158003000a01ac0398b971926318c6ab8269086209f44948d2c9927171c40e8ca50b5e33746498c6d1abe09a4218827d125234ca66ecc731ac609a4218827d125234da649c5b10b5e4f1c27f84bf258e09ac1748c92972f164c2e385d91916206441283ef194a16bc2c785911a0e33d47198cdd09fe09ac13492c7091e2e5a645cd1d07a613a46864c078bb2163c6038cf51c4e347427482df103e36ac43685710ae61c3438a818311263752603c5c7194a17646458db51bca301c7198037103a31b42368dde9c67427c68087d124220f4a6efc58f006e3474ae3881d103e037c72a886d09d2377a6f2c58f1a0e398c6398d1d2b8e13a4236881f01be21b46efc573030602ca603c4a70b8e32942ec85b10b26301c27f886f1036210424f80df1bbe11b49fa928e9bbf30fc1748c329b7716445bc4db58b8e32942d88cfb1c7600dc40e8e37278e0ba465a4c8b8b8e32942ec85930b220224018881d07ae207c40d886d1082127c0728dbb1916301c27f8e3f08ee13a45bc4c8b8b1e340472a82e509d20b7c2b885731bbe322c6da4dbb8b1e341c73182e509d20b7c2b885731bca36ec645c70d0306224a603c4ff0b6216b42c884bf251e005c207843316f213a46134261911a00fc2d885c704c2301c22e8031194a20741eb8819104a483c1f78d190bb2340467a8cfb1a0e150c27f84be980f098401f85c7180e207401585d917e5301e01f888d04c2301c2d885af0b8e164c2c785d908ea34049fe8cfb089e32946838c8b19ea0fbc6e4c829104a20d440c842b00060f5a645c591278e13fc64584ef16f1344e27f8ba2994b164427186c107a6217e42f8524980f176461f42a389ae30ca130c88d007e301c130844f089a171c01b881d0b5e372431982a3194a02cc0db82e91a2532962e38037103a16c42d78c6d18d22fdc2a1801b09890a8e32a85c7006e20742d8859301be128c41f8841104a206c1f783d909c613bc6198ca503760a8c1ca4ca585ca37ec6524dc984c2113c39a8e331b92171c01b881d0b5e4ff41728dde9c670b946ec4e1789de366e58e8cb484c3171c01b83d72b8e098440c80df0caa47ec9078d9b0c661cd470b80b31b91385e2c7857f170937261728c569b3716bc2c9858f08ea11a4634842b000a01ac0398c4904d20a0c13e89291885301e2e3803708ba0f5cae382611032039432a920f05ca34646038c190e6a11a43194d198b26163caf6488d911a00fa689ccb527fa32ea619cc6d1872318c9e38c72911b171c3a485930b1e07540e7873d185a344c739845b09d221bc293881f1036039443688410ae215cc24e8c330cb61c5444687c505d2064a689c5c70056207472c85b119a64a7466684ef1909334e2c9858f0a863914227886f1032206c90788410856127c24e806f01be195463f8475016615fc3194c858b1e2e9240ec4d7103930ce2ec8d12903b0f6490887d18b1e164433184b08a4f164c24f881d07a512ce214860b1aa100fe3e8803f19a6163c2c885271c2e00d422e845b089e321473c8e4b0c224ff472f80f309b212cc3c9881f07b2174c9f58d188aeb0a8405845278a4e175c3e8844d07c5149e6198e7f0fa2113401f8cd31b36397c2938e6d082254e4719882f0bae013c3d2920d007a321407295e28a4f16440a884cf0a4e15d4424885c9b37175c3e8844d1b364efc6424d9b8fa21134229845f1c9639e43088bf71a83003c90648478c222fda3e8cc331a82372401f8cd3029e1f4470b95e7108e1e946cd800080eb01d403d87e09a83350461995e78fa2385c2c9849f1b370394af34d419b36) (ReplayFast.packedGroup 6 0x2f6468c8e37183212cc41f8825279a2e5c70d4bd9906e20cc436884109663074613858f0ae6060c0c68bed008247d2259c59309652e5e20895ee8a73164c2c785391ac24b1c2478b9a8aeb15d41514a5d8306486a2bac44d08e611bc232803f0b2615d426f8c791c7e34644198841093e0394613457584c200fc2c98d2d10ba2184907884310d6127c24e86550a5234640728c188a53164c2c78c7918d215c4214870d0c0a18ba151c03f054614a421389b7296615d2294c2a3296614a2423c60f0c221542294c2a30a52211c130803f241a4b6452e8b970b222f645eec3f717452f662c98b94972f114c0078b9701ca2f64a3f8e3b09ce32d25ecc0890b220fdc4de9255041629ac0498abc972f30842738bec94bb16445c1859307ee2dda493ccc709ce398a431c4df09da330242fc6110b89211e2948261108b106c1f1452984c200fc294920d084e4b644db94b3004610442ba884709b613b442245758aea30e2422d2d908220984906800f296626dc213803f0b26211442f8bf319ea03941f7849f108620a242fd4b304c2483401192d90822211c174803e908f16445f68caf01ca49aa422c86308a60ba46638cbb108e32d2294c261007e14a4906800f004600f4020804316fa4b6420888450fa2217c1f7882f0f4a218c1748c3927f62fb2431cc3f1a023434229884719f5217e7138c631c42114c4238e1a908b212c41383ef195e0ba467a452984c2483401f803d0082010c2948b7d08be15d61748c3e8a5330e422f8b7c8967039424f42a3854612ca251c0311a3220c41eb42a3807e0984151845d08b6113c29485751c7e249c30988450946217c6ec44a38b261cd4723863301be195425148458b9220fc4228841104a2124431881b07de29643e88d2d07b200d43cb4a5989c613bc26b879690bf172452e8e371c2e172452e8e37172e296442f83d91c76206441284c307de13fc70d4b9786b2356c6c29215066e2c7a52ec81d14b300dc01a8cfb260e32d2493cbdd0b1a18c431a877d0e421cd46ec89270cba4c341678d84924f18c432e86350c621df45ee85c90b1a1dac4938e37103a00ac60c49278b260f3c52e8a590a1614043598413124e171252ec3cf0b22122c2f8850b129217122bac5c90b1a0f343088c25247a18c431a86470efa15d40098023007600e440e8c972b5e219452e93fd2b9e34342e285f1172d29762c88cbb09de2e8a294c58d18d22f1463c86110c6218d43be87350e42315c52e852917b22fde32e876a97b319d41678c4c94bb1df45e2858d0b2219143b585f10d662964248807f17ee31b426b8ba294b3164c2c88b988a530f342e2821d044630fc1658c4c8547098401f85930b222ab42948bd9093e127406f86550c6252b430285bd0c2234dc05982a3011a294452c933714b934de2c7944917090a8e2e48ca50b26163c63484291066483c413881907de489c15183d297b3172465285930b1e20fc4208825241e206c1f783d710de489c1e98023000600c427484d708561e5c31889ad17ce15d603d8574935b31a471f8d9b1c6d1e5e2de86111c6e386c71d93c7196914a601f85c9194a09842c9858f0c6a18cc30285bd0c22195424e883f10822094907881b07de10a491383d31c3638ec65a84d7278e38da259c5290f2e31745ec8261007e163c2c685911af620fc4228825241e212443683ef1bf20f2c2598cef043a303407289ad08a6117c6ff8e0b0c2218c431a865d0cbe1c843b585f11a6e17124d6c21d17b216342c88aad1a3237fc30886310c6a36946e782731aa251e490b886524060a6c4d64da58e1a163c9f387351956382c2768570896735ec41f882507de37e41e5884510da2f64130803f0b1e163425982e504e2373c6a882210c2651f4a408f050cba197c38687231c161dac22f85f10ae2171426995cf1c0535ee1308c930b26128c24f865508a618c43088dfe9a6f198498695cf1af6380c07a84b889670b946e78aad0966117c705479797b2098401f858d0f2e18c431a877d1a6e369432382a12bb236ac1e68c251402573c96e84169b5751245a6848a9b4b164c2c7923d28922e6a69bc6550b2602cc06f84a3107e483c14d93811aa20fd46ff95891a5300ec01c8d3719dd0fd62c9858f00e6182c1fa479797b2164c2c7858d0c0a16dc307860d0c22184c6ff8d5100e60fd4419882710820fbc6fc8797016653ac06f84a3093e195422886331c1603a4394841d0fc21dac282840e8f2f2d346ff94490f2d2d362c9858f0b222ebc1fb8b9a8f2f164c3198655093a128c22880df1c16391c6e793170f2e0fdc5598ba106d62c6a3cbc59116422af41b58bb48a5314a43cb93eb18b9219631886350c8e1df437e876b0d5e521a3cbc2610b1e2a845b48b4f08a6024c22f8dff14ae382c308857f0c6914a65ec803f04c216346778c0d0a5234f416982e505d235ec6e78cab01f61e5c62e82711aa251f419f865d0cbe2022294ccef005200fc2e485910fa61f5c3ea88250f4621fc1f78df90a52381c4328e0309fe2d347618d290bd201342fe849b00c521963eb87a30fa621242c785910cc61f4425c84d309b6001c7058cab00c603946fd8c5c8a531f5443f87d710ca00fc2e485910d8214a42ff81570bd236941248d2884c3175c1304d5f908220ca699c7810d561b7a66ec58f19b934b62c8948a9a0f))) (q (ReplayFast.packedGroup 6 0xc0ac87c70a4e15ec5bb944914c61e5c50c8701022a37fc6558453163a3172293c5910b262e64293852b0d0e2e7a3e3c26102b21fdc5ae85930b1e2e544a28ba5128e0fdc36787c7103b12ec2d247f78b222e8a3dfcdff08b638fa3ccc44f08a2382a3cbc15900060984906803d18fe114c722470188b6135c22e844f09de26b2367c48b0fc213fc20181eb0ae615622bac7c7091515ce38087050b8914e632387e082b314e40ac8003007e39cc2b98e1108b613a45be4573800609842b98159000639cc29c8261007e117c5be920d09da01046664573a39231fa29cc5930b2214e42198b990ae614e421981590006098401f85930a4e14ac5cf45738a7210cc2b9803e8a4f164c2938b948ae7164c3438b948a73163c29c8bb9007e1a1c5d2457181a2124229cc1590546000c130803f0b1e14ac5d285279ce613a427684b39c2233341f8c04107c905662c7859102b20fc45d785930b2221721f8c00304c200fc25985270a8639642948e2d0b26164420b8c2d0852013c3e8941707e114a62088c2d1c22396401585cf1039149e0ac82a2896705642c7859116ca150c0ac826107c6000c01f85911cb2384426b8b58893b16445b344638ebe120c28c415982b200fc2c78ba508572da429583f58d0e2ee21f7c32124622c020acc03f000605642a183ef07ea00fc13080030c22056421583d1079a16345be894508ba21941d08bc51a7e095c5e78bd1163e4fdc19b8bd487eb00fc001861102b210ac91e83f508ba31fa215c5430b2610cc1f78b9482b3000c0ac84631c2105662a1800304c200fc0ac8e1108534b0472c84db199905662a1800304c20564295842882b3164c5ca851b000600fc0e781d90e7a2eac29983f7143e4e3c57d86cf0642228444c87bf0fee056416a8b9288530f8c70843f58b262dda1f7c4d71cb10a8e2c78591175d000e151800308ea14a42ba842b1c1611b46ff844d007e164c2c784b307de18142de842910a2355c41943ef8a520a8c2ba8003085600fc23a8e0b0966134c70184ed195603f4226846d1bfe09842c985391aa20fd4419882710820fbc24f849d1bf2037c32a885109fe18bc33b84c1289210ec9a444b38546113429480030aea10ac236847504c200fc2598e0b1bfe164c2c785391aa20fd441b883310da210441744b388ea382c2368dff089a164c2c786050b7a183c214883710661e4c436882710821f442b983ef093e380c0c18df901be13fc9e384bf19560ba421d8cef007602b2215c46d08ea146c226803f0b9209842c9858f08560f4c2938819103e206c06f8825109221b442083ef0fa2127432a84b31c7e386c71b85730ae213fc0c1870d0c5e07342de8797097e10ec17480ad007633ea259c593007e172421583d31036210424e8655103e21b440c920f04c2163c21483f50c0a14e43178d650e1a15c2215c5c909d213bc26b8e3f198e395421583ef1c4e4f1c2de8539184e3594437883107e910ae2c9858f1b91000e2ba85290546113401f85c90b26163c25984771056218441f879907de20a4412883510320f5c0018031085631a241fc03f0b92113426b883f0a36164c1f484ff1096195424e884110360f5c437803117cd212e01f85c9089a135c41f84ef04c2212c2518c39186603f42de84c10af618ba425c03f09de098452c8cb50c5e03f42bd84c0907f31b42518e3690570a8c29484b3089a218415184b30aea113401f85c90b220f4c40c882510920fbc3e887991056344c636482b87a6206c4208819241e2f623cccc630946386a259c5750a520a8c01f884d096600fc2e4844d07a6206c4208469109611342c9803f0b920f4c40d8841093a195440f886d0c2209842c787990ae112ce01f82a30a5215d442684690c22113413085930b223174705882b1bf23034259883f10921f4470184ff17223212415c5930b1e0fbc415882910da210c417484d889a11a44268e0b09a6380c2768cab01fa31742c985911926127c41f882507de37e427f84c110bb10cc5cc484d8b9213a463c803107ae206c420884a8aeb14a4151844d007e21742ba8469109a21ac70384e91cc521ae2e48ca509be382a2bac44d0b9215d4652886198ba37fc68c8833108212cc606485d889a172423a846d10c2329470584df1a522172430c5c90b26163c7038e3b1cc613a464283d3258e2064907842b07ea01ac2228d6290bb17242c98ca51a5a37fc705885d10c2483c421886b07ea127c66e8d5101be2972426c5290546113401f85c9109a381c639852701ca3082426c2a308d21844294844d007e172413085930b1e32946968e0b10c2210c435882f893a15c432a87998e1a18ba2bace0718e6128c71d4529854611342ba847308de11942948c731c763464419884109663082294c261007e14a43cc883f104a483c4268d1918f213b4417484d8b2238fc60c84ed279a32d470d804117f51e661308529007e212c27687991066209c41784b317da01041f2841107de304a417c59117ce30e49e6804117f6318a3ccc5930b1e2f646348be7187210ac1fa804100d631241f2841118c60fbc3f49455105e09f43cc8c42909731e42598c268a53098401f8b970fa2212c4268841106a21ac2948bd98966346460c45298b2614a25cbc5930b222f646368b9718c60fbc415882910da210c41a8529893a19542944bd98b22) (q (ReplayFast.packedGroup 6 0x398c22d845f1c0e31cc2ed91c8909b1bec13088270d561d5c0fb858d000657140f593bd0aa920fe5a789a509362daa419c7570a161f1a413c1f703e216343b588270796100c1fb8003125e17542b948278a32152c24547058df609840f58d2703ee163400195c526ee1bec219848b08060fdc1e5826103ee163400195c50d561dac38285d5104d1bee13080d103e207ac001867f0e8607540e7873d0ebe1d6424485170a320f3c33786fb0a5620cc5a78a071a46349c52b8b6f106f0dfc38d46fb8ebe09840f884890a32000c337851703d61bec69386910bb6105c29946fb8ebe09840f884890a32000c33783cf01a21924326800310661bec5a748338c8e10542d289510936235237dc93910990986001867f0e8e1d0c0e7873d04c2146c40e86fb106620dc29583f7091a12441e68433087a24e45078b89107e19bc426c82b0b8920fe9c78f5f15ea156c19094c30d9a045444d8a61112a280438b8b8a906f20cc37d883f106e1f8241fc2610a661bec3ac8261106620fc27f84830e0251cc32383cb000621342bd80030baa52e2426c9392bbe162a41fc48d106f10cc5a748338df6207413088330a5621342468837092120ce41986fb04c220fc299484d80061bec419826109fe141442684830e5e1c02426c6fd000616343b5872f03da155241fc81d00060fdc2468491107e16d42e18696907f000c41f8463109719bc258483f8dfa000c0f485030e5e1552419c44d0df6000c419843d0baa18d241bc43d079a000c2268647125e22da419c7e1082a20be323949e8e3715b438d92c48fa3176c1f146fb8df61f443f0882f091920c62ed83e500261712417c6490006163c4a685d52a7d1f4637d80030b1e0f343e883f7129a12442d2882b8bb6105a40ec64d080612423e8c58f16d11bee13080030e8e163c0e781d90e7a19bc5b4852b07ee28945dc938f09772c0419094e48973163c2c88dff1c06317407a84b924023462130c0030b1e098437d84bb0cde143440e44bb8ebe349400184bb0baa169237dc2610b1e1244286c3f716d112ee2c7894c89630f342ea885e84c3000c2c682610fc212441e6843d07ee100c20a8827093b5714337866b03e6145221dc3cd0cde24e42e242618006175400183f50cde1d7c69286490c9a09842e244158baa000a1fac75f0fa22072130c01304c211349069325125d09863ac826103d224e4219850d091909863af8a4d125d05663a8874f2b6900fe2dc85bb08061e4a001c159000600fc21d84150df612742c88bdd04c21bec0ac85911055098637d83f502b209842c883cf09621bec24e859117b912c65d184bb128a1e4a21dc1590df6127421d84b0905720745d144b18b222f7420d443b905600fc130815907ea1bec417849d000610ec73384e7199910ee41883c90b22010407e920d09621e5c1fb83fb129200842b9843a89630104258482b807e000c41581590006399a418c433241a010443189270a8620c427384db1c9d20c666084cd197520be37d849d02b20fe420d46fb8b26000c0ac86fb172a00fc73384df09ce39cca628ccc9057133472c474982f2008237dc159083a1272259c3811565105620a8e66896315f48fa449d8b262d5c1fa81590006098401f87490b1a073c25983cf093a12ec4978b5d0b4a1e4c28584030ae6171421e87e103d607dc06885570ed6269437d8b6b09362d3c2588d2716de1a0c5b687831656563c44746fb8b1a1bec3c08b6f0d062db23c9c5a50916124421e81f12baa1712259c5910f26000c130803f09662e8a3c9c3f502b220743c9875f0fa31d6424193af0a291e4e1fa882b03e21f8421f813d02b2207420283cb0006098401f8e5909661f443c9881f105e000c01f8e11125e173c1ec8023004120be21983e29057056440e840307960fd413085150eae1abc3e387e1087a209e49785c48f8f07ac242855887eb05642c9858f0b220fd45d78b9b0f8e2076289851103e21d7c24847c7969a2da2215d2f707590fd62c783f516d110562718e1087eb163c5d2858f0b262e6c5a681590b222ebc130803f082a2e141fa8bb7093626fc06884910ebe55acaa3851687eb164c2c78b9b0b222ebc32395b707e910562c7859317362d342c88baf129a0f3c5e6842b0c6e0f7c20a442babaa29343af86af091610d42e24159807e163c2c887c702b210ac5d744b39cb2135c26d84b28a53122c246875f085307c428c415982b2000c01f8429103a209c294848b091a1d640f58558904f10a40ac882f09160564214882f0f2e545c1e782610c8e209c2bd882b097616944a888d5093624e2415c59110562ec2417c81d0f8e000c01f84111c2230b42e784e919a639ca415c5912a2e1e5c4de857b09362e0a413c81d08521f1c130803f0b22209c3448bb4904f0f3c25d852b0b4a254c3418954903b10a40ac882710560f3c130849d125e2072415c591091613fc5b34827904e10a40ac8261093a15d41e5882b0fc21b3c0f589550dfa1562415c42902b2209c24e857507961c04130858d0ece19244978b6f0af62192413c03f0d121f1a3cbc48b091a1d649a347018aa2154c3ac93508853164c01f87c708521a245d0452782fe4baa214c5930f8e05640018261007e512437e85270af62ddc3cb8559085205e42c98a6314321c0408a8dff1956114c090803918b91e5e2c9803f04c2) (ReplayFast.packedGroup 6 0x5d43a181d5039e1cf41fa83e5008247cc9da92a707de48ac1d68b1a87eb24fc4a084a30872171435983df07fa12e41fa95a68973128c21ec52b0d2d10ee21c84a308ce00f405194490c6e0f94348852b1be910a60ca8415277e000c0ca91ff0b2600fc2c78b9b082a128c0ba8941127e0a8c2db843c832b000c01f85930b1e2e6c2518175082a250449f8591173216340ca842916ee0a8c2db86b30876070c8f481e5041626e4a07849b254a2e7429592a707de51dc348443d838a10ee398863488530654001803f0b26163c5cd8415128224fc2c88b990b1a10a458d87090742128c21c85c50d660fd434c87250ed6192c6c044298b22164c01f8b99127e000c2c78b9b094610544a084390b8a1acc0ba87430b1a0fd40e181e5041a2ce42148ba10e4a1bf4314876b173a2acc32581c915b110a6001867f0e86073c39e836108271bec38c43f5894636221d6c67f037e0714532820d06b21cc450c8b3917421c6445488b30ffe205419d83ad054e0c5418e830f15f10db61c38698832b164c01f80030b1e2e6c2518175032a10542c9803f128224fc2c78b9b00062ddc3cc82a30b6e48f43df42a38ae612c42ab4195800600fc2c9858f1736128c20a846d28921a620acc59316ad00fe00185d506da06543a784131a4a056415183f50ea200fc214843b125e171421e87e101a220fa21dc19507ea0fbc0014429832a0a8c1fa800326ae1c9c34c441385460fd40ca874d000619fc3a181d5039e1cf42c8841508524d5c691872714d61a445da8ba30f062d042098a22885310542c8894912960a8c1fa81950ea2000c5c183ef1762126c4de8b6701a24eb21f7c7810efa1a421b6c2a3032a1d443a680030dae0db4219848b079a13fc297436d8006065436b83f506da1df49bb436d8006065436b83f506da1c9c20a869086db0a8c0ca800326aa175439293d6854710a418a858f0b222ebc15183ef160248c44b6922285470654151842906da50021f7c58f032a0a8c21486bb07ea000c18f8b430efe4dda1b6c58f0b222ebc18a87510e9e0fdc1b68a2512da0fba214c2a30d760fd40ca80030cfe1d1c2c781cf0e7a16445d78b6907ee056428d86cd1056228c348881507621dfc5a142a3832a0a8c3a880030b1e2ee436b95b716d10fd61fa80030cde06543a8874f0b1e16445d7850d06d90fd60ca874d0ea2000c33783cd086616f4392865f06c90f3e52b8113140d0f3624587c70fc10db62148490832b000c0ca836d079a19bc1e784b90a510f3e0ca858f174a10cc21f8003079a19bc2e185c108760db40ca867f039e1cf45be83cf0ece191c241848708c60fd45d4938f03c2050428d849b15f6287c4dd8b5d0a562eac0768321248e530c24ec11314cd0f3e33586710b1a571424e922b07461674a098bcf17a22c7c57d833705e22f54a2d8bd2879b0db40ca85f9079a0f3c4a284150b4a1b3c21e85c50d66209c40e43cf86da065400183cf0bb64c945ae43cf86da17e41e681950b1a251431643cd879e0f341e585748c5b169401f87930ae6171421e87e103ee20cc3b545f9832a321221dc1950b1e2e941b6819508761e5c25cc3f716b910ee1b681950006163421d81f7090e571441386b3128a217a21dc433087a0db4001881d087619b437e885f0b6a18d221dc58d00060db421d881d032a2514258443b8cde15540f481ed08c657121b6c1950fed0d962ea862c84c315cc2e2843d0aad065621d86bb04c2000c2c78591175e0d940ca836d14d64ddc251c66d0cde2d521b6c591176a16342b68be106da191cae2937686db16442c78baf0e8607540e78bb11bd22ed433f843325921c04590866f06da1a443c585db1ad50656130859106ca2ed42c78baf08761aec001867f0e8e1d0c0e7873d0ab64ef438b86610cda19bc45788a9113a1ffc4178a6b0b161134219846f08ea156429381eb164227cc1b692df032a34bc5d884b909ca13643648e370bf2128a417c66d0b7a17542c78591175e348c31a478ba69e49ca1b2c261000620bc397858f0b222ebc37e8949129616343c58433087a2e0c4268a6b0ad637ac42893a506ca2c82428c59126325584663484d8dfa17540ba8a010cde4c642e285a50382078c0f28b13092120be39880028f174fcc33787008e0b05fc3848352887709842c8843b14451bee4598815075d10ee130878b0b1e16445d78003087629ac08c8705176a280498c8bc90df51c162c882610e0a0df455e47058e1a164413080030f16046421d8a6b0b1e2ebc20a86990cda1c14691882e8e0b1634336866f2b8a2d545e481b917a910ee2c8843b16820e7c08a81830cfe1d0c0ea81cf0e7a048c37d883717691bee2c889491296163c5d7858d0dfa577caee876b15fe1b4c18c8c9c887704540c185911292252c2c78baf0e8616340ea81cf0e7a0e9c21d8bb50dfa577c091832317923274369876a887719fc38d837907022a52209c3790e35098613081f1082610ec2c78bb916d212ee355852b149910ee2c7800308262da41fb882b00061d1c2c781cf03b21cf451284bb0d76520c9c7441384c207dc2c680030df65714413883309160f344268501082624bc20a87928827098437d8705104e213428088330916150c21e86b30d5607dc2c680032b8a214421d85db08252146428885d10bf12c4001485d92a6148c47148518006)))) (q (q (ReplayFast.packedGroup 6 0x1e46287840e8f17482c092474b86820b023a4ca29141e125450c4747991a08a468d4743809a1cf62e5943c8e4f16b42dc86988e3705d4a24857f0382070c38bc46d19151c0619686ad0dcd1beeaba95768d9f2dfc3448b8e8d9b25b49c746c9864a0c8c509465b82b6081c999462d88a6117484445f98c2211222e0cda91879164e2c98f7b089e3dfa2c9c45d08a6450a2c8d341012915d631f84768a1b157c91b416b82d6276a25cc2251f7a447c168901e8133117404c44b38ba617348a541878b9655e204cc18701311056110959e855b1ab418742ab882a33b415584b919510aae20a8ced0a1a00bca1f84b30556167410b83a107464d7c6bc82a911e20ab47078c0b009a5194a34450d855610541d0839f18b6095c64b8d3f1af2353c19b8cd71b9912ce20a850d0966325a155c415055632a467684b985a232e2155c4b9082a33b42ce821707420e8c1d284b314ea23d41178575287e00bc9af8d7905561e243e9943723b915d620a8ced18b6095c6bc8575059637322bac3a1073e335a259c3a1073e12cc2868dcd19ae316a25cc3a1074629ec2868257097235e2286c41519da022468f945889730e8c1d08a7b0966373420a8ced05a64f8470a44b3882a33b41378d1f1a9d105625984151af2092c6d194bd05923852259c59d1c1e17a420a8d790496368c1788c0b009a08d43ef84b3042e0e8c62d9445287e12e4286800b078a23c46fe82512826353a286c415055a35e225ccc5b287e51142ce8e0f0bd210546bc824b1b460bc4605804d046a1f7c10b83a10eaa0e8c3b18911001603c465493e51c2a1b843618ae2882b10541258da28967092c2ce8da3082a35e417893e71816368c1d183a51952053c4f344159aaa326c70a82e119510db61d083a3057105ae1d38e64824f081c104896881eb30a40a684151c1a0db4622881b10fe208c3d2881923f620942e580f51a1e1af401381272836019423f816b1435105625980f51a1e1af40138127082a053405d8c2f048a092c7208d3b1b820f1410b814f00ca1e6c8fd8789046601cc13e93811acd12ce07a8d0f013631ec0728127029a3834a82836d88ba0db463d4439843201b43c444298086568207ac14d085210e470684b9185211fc2e680f50b3212cc4558499093611cc5bb44b981ea10e47068c2f1c8210a42cc847b156512ce21480bb0bfa220c3ec8d3d185110e607a843906db16542cc844d2492308a07acc2918f603d473d85d106da3904a488a151ace113422bc0e5039510ee9a1886e86db03d473d85d118f601bc1e28127005e10a410a91dd0fa61e2420a800881eb03d4093c5970b320134027897881eb31ec07a874b08a6390207acc7b0eb607bc1b68e41142a359c03684391c1a176ca588e57078e115c077841501ea049c664436d98f60f140378457082a10ea093cd93008220ec338812706da0d5222bc02f085208543c887a9247d10ee0048c7a88735544214c215087210ec70683c1006e174c61484291c8212cc63d800900de115c20a886f245a013401644b389664e0413e84291c8230a421d8e0d0ba60a0c69d844f10de20648fd946f029912ce2148e41185210ec70685d3006e0f0410a85970b32359c137827100e6182c6f68c7b089e10f4437847b1032208c71487a5256234ec0268a9b00ca1e2406f810d1c5e3322214c439142a359c1388429284231ea21dc4392962395c1e38215136e31ec017827104ea359c6f68a150c26051c7208655029a00b4004806f0b9a02ec2fe841510fa10ec3c444399cf610e46b3826f04e237b463d82e905a633245a58d92887b113cab88d1c8877013461444399cf60ba473d8439001231ec03c8445067e25d221cce7b05ca37b2214c26f1269105607980f11b26532c72b43f58ee60c94438880f28c220321f7c5d727ad0eb698291dc83b31c643a0865a83ab4dfc0b992811aba07020e7c6ab0a210656433885482b30e94327876a807f3a2474b82d31d09000e0ac85910b2600fc5cc81d90a561aac0ca8a63000619fc3a181d5039e1cf45ca83ad2b562e8441b8a18875b164c01f8b9502b216445cc81d90d5610e41fe819514c610544a0893f000619fc3a1858d03aa073c39e85c5143204540918bc9075a2e843069258875b12cc38d41d98b22164c01f8b9902b20654531841500061d1c0e781d90e7a2e7c5ca83ef075a28642c98b95173e16445cc867f0e8e073c0ec873d08520c541fa8af926f648c21f7c67f0ce228641f7842882fb05f43a44159807e056221cc03f0b262d5c01f8593032a298c2c88b99000619fc3a381cf03b21cf421c866f0cd64e3c2888b9515f228642958b9f064210a221cc03f082a000c1d6841a88530454291921e87eb0c54190831d173e2ce435587830dcd0eb62c88593087a2e620cac03f0b260eb40ca841d16ad06562c9803f16ae146c2c9803f0b1e2e6c0ca857f1742156c20a85911732000c33f87470e861cf42958b9f0896286438b88af113a1b341f7c315064248c457c43ad807e164c2c78b9b032a15f42bf84150b222e6400187d1241a003c1d6852b0d2216f4336866f088e51ca1d6c415007e164c2c78b9b032a15f4906800f00061f444a0893f075a15cca3f8ce128e50eb62c9859117320ff420d4195800600fc2c9858f173616445cc893f128210540ca84290876128c21c85c50d66) (q (ReplayFast.packedGroup 6 0x1c62da85bf0c5e0a8464e8923044208741b5841500e2065c128904d0446436429086f10ee6096c406889505a61c620cbc197123908be150893c832f12b40cb85210ee6088c110834f06a21bac0b98c5d06d608bc406889511d61c742b3894c832f088c110834f02c205cc66e8c5d06d614840388c9d082a0e7400e821f0026248448988e90b1e159c25688cd015a316c04681971ea20bcc7b5436b8a4201c464e822304420ddc1c0836b17c223a2290c52111ba12b62da85bf0959148620a8071193a08844928521123e0d74128869f123233b410e904d044643642e185b50d260b4c87a469f882a01c464e8221124a148448f835d04a2088c9c34521993a24941048415017a037c038839d0446007410f8221002631741a78cdd02e6253c0b08919015a23b42c78375011a3d447b582f105e61e541d4425bab362352117c7732b3634ac4634071993a23dc4868cc1045e2394695880b0ffe204c3e2820300e223cc62e88ff24c223ea117cc9d121a330447b877319ea23cc67783150756202c3ff80718de21dcc4618223043e01c4477886519da23f448488df0a421a7a038c41504460874109821f04420aa486c905d2166446419d8edb04b608bc69e802900e21f4a677ccf511e632744868cc111ee088c10f8cef19f62f9c4774cfb862e1efa67ac22304422f82660c8f7044608846608379069e05cc4724cef8b86088c10e85b5298133b6111821f065e2f9a41ac8351419330666088f699bb088c10f822106a20d3c3ab940899af16d42df862e99a7088c10f832b061a0c2c3a781e1077d243e106931a882b243c14c8951052e1052666d5c1071533263b98dbc882b23544878415198f126449f4cbf929a32fc4754cc186c223ca65fc5611289239e47388e506be23ca473c35d06ea239a1b5c8f7124a0dac48d4cbb802616d41f24cb986c2566a20ac0db0ca210522a0c6f702da08143ba8fec832b06542a04cb5854218c2657c2711da932ae8c7908305a6445a654c505081932963b88718993b16d42df829f0c5d31760bf8c5c992713fc7614c8b86a60d3c30d8d60983305cc60c83550cf21d3415e832b08e1321636886d70ed502be0db807b015d31fe237920c98f72dbc52b856716d131e61c381c098e717a42e685fe978b00d45e24c718ebe1d4436f4bc98d5217da5e2d26707b1229e86288a7178a2f22266c4e3099a4672636c4df09ba13248d04c698ac215b45dd4c63840608044cc4c5d84460884384835698b7080c10088cc98af15642a986fd0b1524ce74e81bc87930f244994c4d9d9e3acc1698ec898931e0436f43cb8d4a0f2a621c72f0c6930fe3c086e098731d6439b4c338f061e041524c2f8d5a0c420cbc0bd25c2065a616c38308e12a360158a8c9853117426b8fa4984f1d5c39b479782d215941ba879698471e340324c21840e554a27dcf4b1e610f2e25484fa87930f241e5841697273e6c7d484d71f610416082921d1725057e1bd815e983b3ed47ee82d31fc930661c18be09827437c1699104981b0ecc80a4c0b9dc24a425fdc6ad0dc52fce83d90eb04e23e225f6c1ef0ed52f9e356830c97c305cc1a74bdd9132465c2298f9897b30b94171903697ab442c169916497a711e45064bd18bce218a5e7d43918892a365468064979b14dc9fc4bc9a06e13648dc4bc58a36484a0edc36b03b520ce29694710a3120be419882e973f42a4168912c973b08341c4929097333a347438e84972f42a483282c920ed2e467b98fb0971f46dc8d184d723852dfe323848a96eb0a541344b65853209a25acc2e520c52d5e9c19232969b402c808853720192d2e33b84be964314ac6994b018baa18c257fc6d70f0d2be657c82e5105d2be657c8fcb059e3eda57cc2cd05ce41a2571c76b0a96213256cc7290e421daa54ac4690fc129d63bd852d0dcd12e67de84b894bb1834307876a94b3116c22f8f9892eb174c4ba4a2387fa286e35b94e8942b40dc7e282d31fdd284e16f82d7231527ce3bd86e693cf041c91149db827a24424d6c75f0ea21b9a220c0d5088125e6346868f0b8925d601b923907b1254e85286c3214d1c063c1870092974cd44a5900709c640524a5c4e509ce45d24a4d01f09be406a4a3c7332b85250643f8838926b17c4355840e924f117401883d692231aac28a48f588da50aa478c06f012d22de24b8b38897b0f2c1fe813d097922ce31a86110b2512f628a84bd0b8922a601888a38b9617a46e848a1a0f21b0483d4899889e11747d0444188821f82435cf47031a3f22433c8c12461219635b906690c72dd462244b989724242383c70706ad200e1b382a926c2200c5c648618bd2515a42fc5f5049248c4121485da882261a42ad2890bfd214630c854708911876042861d04d12136ae784c4906f2094a35483385a60b941748fe8905f20bc16882e3223520be80a82cb1fe520ae8c784ef22e120561af92c28337159c0cd47f78b5e16f434c47c78f8e32fc3fb8089104e378c40a8d8d1aaa0b9c73548158fee02243e38815104f0e840f281ed073e0e2cad8838c902b1f1c65f82cd1bc51f1e9f387c68fef1f1c9f58c708f8f1f1c9f087f68f8f34143e38d8d0596378a3fbcd050f8e36341698e6a8f8f0e841d18d551cd60ba49af8cbe8f7f0aa488447998b2e4c42160d30d05811e5e04993228f27050c35b82370625) (ReplayFast.packedGroup 6 0xe1c5998b17072e081c19186f702da0e6456a829b022e04341148119054e15e49198869100a030c0ee429b8b2a2e140b68207072e165c5c181310b322ddc2c6934b017e0a6c4d847cb8b2e1d8428d8c49135d0e661cc80c90f964bca364c6c9166a0c9c4fd447f809a11fa3a3c5970b2a52dca6595970e8d2dee0f381ef037e108c085800896471d6c3a9810b00121084a038422962b0a84af04b13931a165457ccaf91709063e49c898d031e2ab45998a0f040e165c5c1836f11ce2df20c7c98d0b2a2e140c78af99716157c5be418f831e042c2ad875b0ea60e24210873695cf26342ca8b8b170a159c530418f8ab607bc0f3818f037e24e254acd8f05a234220c7c5950b3249244c68597031e4fac4e994a5136e2a545758ae71c9a0ba467e4aeb9cc20ba46814ae78a6e13545bd4a958b2a32dc65e8c3b1959274e1148cd5191a0b4c64c42298452274a4c8c5bd0b6218c20c7c6330b2a156c2cb81e703de17543988631038216dc2de922129d6131c92b855b03ce07bc0e085950b3249244c68991152a32c46eb8e23031e2c5254ac47b131a16645bb49fd931a16545c28a610a6e063c6f0499183de156c0f381c1131a32dc6ed818f14c12636a488451131a116c700498d88be26dc6354979809a013c23f4955801a4fb24a6c5c90b9a346a49cc5951242299c530855d14d924862ca8d3906d22df227dc4fb21623d4413890429233197c5fb49178c42189c2e2490d8c4618ac46e490589322ea2479c8f3027a144a46ac17f0e124b441a9861d0b6b48a429343a781ca056a0cbc921053e065c2e185b50b7e16ec4824197874e065c00583871242255448b86891289065e20a800b071a065c49088d51232243431495d8921b088c10e82211eae3d9c1698f3291ab248414f88d51242002c1ac890d0e960e343758c5d124625544a6820925f6157c4a2490d8c5224040488938874f002c490829f072a0e2c2df801d074e317411082232b8207ac32386291219254679b8f8905a63da24a7c2e91fcd24fe69e87d30faa24f68fd887f28d20bbc573492582622f5a490ca890016105413e891a923f2194199491b87660a9248cc00b0b862b6a48bc00b06b2170c2da85bf0b762354482829f12aa248c3a5877319921baca69490d88921f821d3c3a7121a254414f8922874f24344a8891711aa18a41d3800b071a3174104800b06b225544a6850d1289245e46a8939092e24fa48ac865081d030632a80c092270a7c1ca490d998e2352034c1ed03ca01a247ec57d02ea23f2485cce50dbd242602c89fc867b159c19e490791c206fa47fc17318f123f6105920891f7421c16a905c91ef036401048f38a222ecc35782bc91df01ec01e84670162175c3088cb4896f03cc25b48ed80ee53c2474c75f0ea21b82473c1190646147c09893f10751180e02093c48c03180c2cd860091cb009ca2543cb8bda2c4a0cac19507950f261e4897890630f2441842a387920a8a130c3c904c115ce1e4857282fb0f240be48e187924c7246fc3c92b7123761e495be91b70f24aef48d9879226422d2c3c90b4923461e493a28c970f2432548cf87924ada466c3c9254d232e1e49258838f0f240e348c987924902463c3c915d518de1e4863680430f2401045c587921712462c46929190e3e094838e9187483420c415d840e057243ac5550ae9217e01883d4904f07b45f647fd8a5e106a3eec7731971133626f84cc8f9f034454a479186b22be23c7d3eb104d1dbe02d885e8a83170c2a0474b99b2002a15ac5c305691c762f887908deb040c3a546f38dfa518a0c3c5d3030d0fbe23283ee8d3f11d472346498d4e56aa220c6490881034e1e4827d082a034a349c76f2839163e01b878e8a831ac4a8545218c9a2632256c32321290ad635882b486d315ac7ae42af89ce5602109c0d92a51031610194de80e30c74734400b882a0abc48082510016084c11082a111aa01c449c95d901223d6a038c00b0c5201c2005c5bf0b6a03140058369015218c21b4c00b00e2007c00981c90b0204940e241c98b6a16fc31840c5855e084c0058071082a088c11080c5041a2e7438d836919a60724591891686d30da40058071018a083438d8b9d055e084c20a82230442334c0e4825121b20dac154891486d705b49a6436980e2002c0628b9d082a236431e833106d21dd446d4369855e002c038820d0e36234437b858f173a084c1988cd311b61ff446542f3a75602a474e42af8446088403892ab1239084e111822100e24aac480821306ba2472109c923053a084a12dc0d10fc1084e109835b04b6248a109c213053e088c11080712556246c1b788f284b70a7c109c223044201c4955891d00e2002c0628b9d041a1c6c1b181c9882a0e742e185b50b7e16ec198832b1192241c47f890b11c223bc05e863d0b1e1502005c9010016088c1108071255610540cbc2511239002e0058900818b1054060c27d0549002e111822100e24aac48e8197053a23ac1b48197082a0a8449188c512a2350c31e81c910161bd437987eb04fe03140608221043a413411190d9043e42c410990f31daa17a42e680290f9e21d400587dd055e4dd20cbc01d002602b40cb88eb044608841b490d91eb602344668cd30552232a0cbc013003a02b4111822100e24aac20a827d074e239c7ad82a50c5223ac0468093119d))) (q (ReplayFast.packedGroup 6 0x352441187a5062a04dc1148c348537030c35e82c705c234840a685970b2a0a6c6ce94a501364a8c70c842518690a6e06186bd058e0b6414d4425a872227a14dc5dd029a08b418a80bf01ea165414d86bb084a35dc3998583089a02ec04d8d7d10c62ffa212c5dd0ec207d4188867107370af400891f8853702fc07a92690d2e19c46bb40c3817e03d4061829b0736346c16d92bd19d50e6e061829b05be0b5c6fb8399817e1c4407a40c3805a030c18a8135017e03d414d873307d60b741638ce3067719c4672429b8536346c1708c8c85370b7416f8cd481870c543b081f5045a0c443a9833b0dc24a6c18a876103ea08b4188833b0ea60a6c37180c286770c5405f80f523d610bc64a8ce3058633aa14dce6f05be3422114c02700ca216c23f41379b9633540a78c34826b04d409b8c9f05ae329a09bc2dd05c6368209acce70736323208bc31915d1043e072843a821b16542cb89d3294a2bac65e40e78cc6199468194cb19c5031e60481511bcd030e2cb8606817f031c1f580c3017e127450f40c7817e048a061c0bf021a031ca58810f018607e40f385990c52039c08b8e0508e611946378e3908f6388c00480ed10f610449da4117818e52c407380bf09d632f408b91cf1009045e3a981e7021e031c39894b101ce13ac65e84dd1ca2365c1df8de1017e1d6c0f780fb06a65502073c4d50842031e2cb85950b32039c31f80c70036130408b81351cc2134470c413589a61f2a08bc10f018618a4073859911ea07e40f38b95120a03b44dd410f817e045c0878bac822f165463481170abe29ca08bc59518d229b2086c1350ac216542cc8b9a81cf04342ca8599022e15845cd8b6901ce11ec09b84d30992134471a8e6f08223862073c0c31c9a039c27484731c01045e08680bf0b2e165409a8a6b14da295c254813708f6393471c94b7022d04de09b84df09d2045ca5b8e511c46104470241379cc248d471a41358b32298a08bc4ed07d5043605f810d14ce043c5d680c30c522ea455b8595174a14f409a8b3b0406045a09ac599172a126414e89ba822f16645ca8597174616341cb8d43102611f40ee8131143d043e05f8a670b2a2e9a086c0bf1c9a04346358a67031a048c65b410da7d633f417482d3196e54046c340e798d6063400440bf817e039c0868e4d12420ba41708cfd049636c2086c55b03de079c14d81bf0b3223d2073c55b03de079c14d81bf045252f405f80c306b211b43988ce519fa19c408b40bf817e0434490855b03de079c14d81bf0b2a2e9429b80e7021e5344575410f8b2e165425f93730e8d0436490855b03de079c14d81bf09aa21a4a5894bd1a05039e05f841f0ab607bc0f3829b037e52c4a5e810c817f24842ca8135017e157c08c8a24817f248409a80c30ab607bc0f3829b037e02a40448229017e039c08c8a2c81cf0e2408c89fe817f0d642ca8599026e082405f8b9b17420e1c16e82d116362d5c1d440bf8186165424c80bf177618a45db40bf817e0f142c6853d084a08241cb8033042a0b7408781190752204c3d781dd01ce012c6114137823225a209ac595174a04d449080c30ab607bc0f3829b037e02a4114853b0a7a0d644dd8bad05ba0b441c38389163e2cec19d820927060ea209ac921006608541e280c30ab607bc0f3829b037e02a405580a3073208a40c185970b1a16542cc89bb172a2e945d182dd0a6e109429e892516761bdc0988137026a1ec408e49258b2e2e8c2ca8ba507062c7c4018afb0656150494c8db692430a6c1f548698ab607bc0f3829b037e030c1f584ed09d611cc70c4795801e006c092429b853608a42ca8ba5036a52dc08588050a6e030c2ad800916f6119463546f7872e02fc66482090f290a6ea5b8229036a042c14d800918de134c3988c86853752dc11481b502161bdc14d88048f9713a470246f7845206d4085855f0d121f2c1c189210dee0cc44344921821634840048c41190e0b1441d8c4e8f9716542af8229036a0d645a187730abe52dc08587cb099220123e5c5970b2a2ebc08587cb144921a60048c5287330e6455b89cf0abe030c2ad81e703de16640df80a913122acc56284990c522b021ccc229021606d4a5b8399100b002463747cb840e249237bc5970b2a474434a852f1cdd0e662cb8595157a2afc2548ab6845308a42ad81e703de0704a5b810b03860e646f086f7156e0df45d646f7818611cc70284e9084239821ccc22903de156c14d81e7038607042ca859907322e9429b88f5156e0df46ed43998216030c26984d108e6108470c429b8b2e16545da8bbb09522eb2114c55b03ce07bc0e080c3038611cc591418f89322e520b6c31d15e9045e6ed8d87036a0b4465b40c3931a063c06185d5022e24e414d822902da2bd214dc75b03de4dfca408356845307d43b08313045a00b20b6caad162e0d8c1548d770e620a7c1c6411781862634556818f0eb607bc3388117021620ec14c816d15ce2984398837b00120d549c08c5882db063c14c855b03ce07bc5898adb262a4e040e14117818619c42ca8597294a156c0f381ef022e2b6c0e04117818616542cc948d131a2ab45738a610e620dec65389fd1bb5043667e85371a05030e589898d141e1d6c3a9855b0e6e0d643868595131a2e1449d89370b322ddc55685971706063c2c681310f96248453094d10712) (q (ReplayFast.packedGroup 6 0x44fc1748ff48f1b3054360878d1035259e46e811c92cb1c941234957807a11cc05844098a0e10224a6c5cb1ba1250e790893985d23e4a49bc04d0bd25172492c2e1210d248614d80b0923304cc12149099d5e1b942ea88dc920b3d1c3618f4891f703ec01048f181d603a406248cb9196046408d8956919725940898976918b2a74a0f48bb930a260418f898a916b18dc28c487b83da07940df4869802e131a42dc5730aa1215607f8144909b1d742ab482f8c6e144a404c613288d201601788f08f4f507c21c87a68f970ba48c547c383ce0af23dfc2e50596449a2a7c54f104d1ed62b985568f63285417482d122551ebe79b9077031a3ee20bdc17b0f4305dc010478d90fe1802287c50f2661020e04184488f170e1430e92d08ed704ec084476191a203b23adcc5f06a11d4e10581468e8f039477e4711905e23ec7dd46f786321efa069c0d305251ba6141861c8d7b015c02980c4821f00ac22e810e8d1717248fb4665a67a130a32bc4951565182622a8bcc8bf7145409e81248bbb37cc1698d748b532bbc1908a068b47168c2d4903109d2405a2d4c4d109a6407a2d1d55d2075166637f83850e6d165ea05832f2461165632387e1091e4db22c6c081018914fe3568fbe8a7b08340b98383037914762ea8ce50fee19ac33684a70c5d13e6355852b0dcd12de25b84f902ae05447dc44f99d72054c74c44b7aad23b02004c00912110f2e00483ca894f002448c449d8012321223fc0092ba510be0048a5c885b0024571442380122132210c00915b10fae004878a858300241604159801205621e3c0092ac50e6600495cc86770024404429b801253f212ec0092b9d091e00495c4845300248e94203801257720fdc009243107e6004896683df002437441e780124c320a6c0092719051e004937c82030024080413780124c3a099c009252d047600488ca821b002491740f58012482a073c0091175038e004876a818b00240fd40c384060dc43e180c4817f237437140bb80122424205406b8012087c38f87250c464a5c2e24065804e117c072957a80c3184c133861d258d00ce2cf842c805b039422e80608013030c1258137017e03d495e802d026e0d6408680650066346c6468009029a253435d84db017e03d40fc81e70b3201ac678933913a231045fa80ed045233f2035c0bb01e6136c5e580e71a92206440f881b1092221443f84b7096a1a2c2fd84f90ee21bbc05f858d0cae22d2004d29b001100ce01982e907d500ce01680bf01ea00cc4e88e4d2672321c032810d03f2079c2cc80e301da250a019c02d0066053466a811d2546352440d887f017600242cb94a924fd0196004811d005a04dc06185970b3201ac03292b1026605341f580e301760ba42d180332546227c40c881b23f621fca34927f076603c617793d080d700b408683c70012165c2cc8d1b01ce33dc2d48c8d09b603cc0a68bf5129a25e4013806b1032227c67893a7082216b429f406b842e1e2403580bb042e47ec43987891252097413e87e919bd01960168cb105d238d2004c0650011038e0168c3505d22fba032c02d0ea6165c3b086df0c0d00ce0168e1905d232b2004c065017e03d46c78033198603ec9ed800918e900ce0168e6f05d23422016c137018602fc07a94b128b610840168033029a03c46818d0919e2136401a85cb07b2208c3d28bf512f22392019c0bf01c603d2016c02d029a173409b80bf01ea1ccc21780c328b601942ed86990ce2363c0f78bfe805b00b40a6829b084200cc10a8137017e03d4061945b296216542cc88c50846051c6078e051c1238040a88979078e03cc037878d03e9051e2108137018602fc07a945b2962051c2728246828f02fc07a81370842053401685cd017600cc39983d9103621fc63985fd0d76195467f8146853702fca6c80f4826f03c403280bf01ea04dc6048bf517fe0b8c5f780fb27b600245f44137853604dc0618065017e03d419d839900120fac6cb8d8f29ba31d21ccc1370186165c17194a71bcd0cee09b80f10186165ca538d08853704dc0788065017e03d414d83ed19c50a6e0a681370b9a14740f7c14d12f202ec2cb83eb11ca4aa442a413781e204dc68d8df705c601946ce8cd501f602fc07a93db0012321a09bc13703dd07d60148aca83df01946bb80f119d60ba465380fb017e03d400493db18b104de0788065017e03d417282e719c6323407d800927b6310209ac03107b1047625394b1296e0432078c24b0185031e00d826a8187031c3b087530dc2030c2cb81f903ea079c0f786070a5e36e2063c0c300ca35cc05f80f503ea1d84016822d062247ac06381350e660cea063c0c300ca35cc338876103ea00b41168311057a0044115406580ca0b3416580bf01ea1af41f5800924fa3102032c2a701861d6c0f7813705aa03c46d083531bee52c46f08c09004e053401680bb009a365c6f380c7099e01943cd91fb26ea0aa44fa40f1826e03c40a680c305aa372c1688ce7017e03d4399859524d2160c35d844d0176030c60188630136369a078c13705a203c408582a7017e03d42ca824b13a6516ca588733005a2a5468184cf17ea009c026815111ca1e843da86090239091e26c8e50826f04dc1cc83ea845303947534137994e02fc07a800924fa3162061c0c3029a348435e82e1053600b4123809b1c32) (ReplayFast.packedGroup 6 0x29cc1b88b489bfb51fca46801b244937ee1858311044630226f5c327167935961928323144127c66b28deb08be3dea08bc11706460c5c4f8416d82da283a6fccaef140e0c7459546e387921b8a6fbc103018937b633883529bd735948a4456f8ad615bc5d64de7945a27fc4fb86f1085537965c58a61298e2df2215c7730855268e4d1900f21020b4488a4361975a2c7c1b08b3a90e31dcca6988709bc729647d6845d2345378612e885a990f18dc28a426d810209b2521ca43190e4abc2d14db98202108a681cdb92332340a4f9c6ab13e52a66a2689e506462a62467c6250efa233c464879893df1df4116859d043e27ba4f0c9e101c5377e10383f586e60fd26edc75713c1376646e8d050e3e038a6ebc3430575375604f80a5004137461a1833a99e305d46784753872a1d4c1c64cf183da209c0b98cf09b9f082c05480ec813300c404c4ccd999a0e526e6cc090bed372e9d284c319e904ce2ce81329b93068c4784cc9879633226e0c4652831239e10388e6957f157c55f4dbd8ee61c6497a938a9b77172449b4db9a3323e6a601c3fd07fe300a6dbc17d0aa521360f6884c9b6b3d1413990549b6309d41378f629b5744e483a82751f0536a67c5907d04e243b26a5c1e9010e231a51fcd1f1a950d761ae8375147d369e26188a69b4b3de4835827121c5368e312861f0cbe237459a871f094d36861aa81770f860d426ced0f11f1e09c48414d9b8746231c01080c502060c4a6cbd0ef1b2e3d841378f429b2f09cc13a90529acf3ce422f90829a9733a462a82711a95190600d947e81930324320462d8c5a359c79d4d9388a645f23f8cb4916821fc45a14d8f8152331e74e8cc69b1b147459a4d878baa4f846c34d899d3a490c92a8ce29b0f34b45f64d8588be114422d8f9490ab1bd442a4b85970a2df42b08a609b03146c20d8c9499a7334c1c84d7da4061fa46bdc015081d35e6297841c9aef1acc2fb4d738b8a31d63598c749ad74404aa48fac9acf18b481f4d6588b611747c24d63a1ca3dec138906c82bb04c40ae4d5f874203123edc5e90fb651a26aec5cd126d1296493845d0949356e01b88a29aaf0ddc13d4d518b9a00a49d44d4f88a611ec2508d5f1419352615985c49a87411c8498891212d34ee05380209a7303ac47880090e392246305807308f622442404d378d6e14ba204c00908120312572c8652bae2eca504d23113d927be11f8d2e863f2b9450489ef063e27e2527c36f06f60df45274d2f8c3e18944648cb09a5b1c8c307863495e30ac41c64ae595ca0c741948af09a5708144be4d298c221f82621cc09061d054e0a98c429a4b0104ad14d21835603125edcc09062512f65ed84bd1a61346e12386969a3332141ab4d13914e287a687c4e520751e863d089ce98d34e646348ba486430c845764d0d90f212e474081989a1328541c648ed807223b24f3c9e7246128561d080e3021b043450a4d0591ba1b7a681c44f1f45340639885d519fb10bc3174cfba5721b84356824299bb186c66e4cf781fe1f0a67ac70925c533c6217870a97df06bc5f74cef8f0613e2676c62b0c463022675c24726ed2f3600a8bcc99cf061c25c4ce38012103a66fd40b24623b0a66ec34704cd336612e928e886f10dc3f0486790ce488a66ac5050a5d334e47e870a8a7f1e0c29f4cc980121032513ca270815331e10581be99871d5c1a18312998304cc1144cbda8460af265cd3f3097d32de30f877d0c4a1c8c658cc0901c532b63ab8343061d329e83d905b05aa3ee264fc3a501c61adc62f4c999932105a64ec0450041326620e852b2a3d325628d951291e748a44794c8d89d6168a643c5a309de290a08bc11713fd32163078a158e0617124f0c7990d6617123d8ca150f6227848534c79ab7a14ca639cc73167531d61fe85f698e727fc28f8b408b5316a45b64c6f8bae5202635c3c911d1317e1d283cb2495054e93d8e8302a63a4262ec57329ad316e26c84ef1f55316612e8c5382024a3a627cf231e5e135c7934c43a4f63a2a620c1b3042130d661a84eb09da453261ad14909de45a2611c4e92001307e27784ed2345139627284e709c246aa60ac3cb0815303e1c583950e561f0cae04c098d6a1ac42e24a5b94b625a2601c57317ff05f42ab4bf78a0a4ac25fad37116f52fbe9fa80b1028a0a6a30cc61901c52fb636986d901c52fa600d844497a3184c2e24bcd803605125e5c0e306ae079c35c4981a45221e425c8bd1033105360a681ab033e26025e2c1e70d350d161a2808108892ebe391872b01c52e9e1998b7b8daa1b74071485590aa0312534ca6914bb055c52e450f80b2143a5abc6c322e92cfe31a86f90b892cd646e86e09647024c048897296371cdc3ab85f711912c4e8598fd105aa430a575c42f084218d2573c4170a0e1072571d283057e0c2a56dc0791916099256cc07701592b2e2ec8d14953b38c48994a9592ce18ba534cea102a63bda52ec14f201d2926772954d227127f6116859d03ce0c144fdc42f0b8927d603b949493a713fc4e8cc570b09273e116859d018a231c11441c183d6078c0e0498d8eae1d3437045098362069406243098a120c240a2498b83de48ac2c1438187020ddc1ba8a6887032cfc1c08a4891cb13940a88c1f178a208c00387a511c9205e0a88817249e00024c0c145018925e62ea8c4292ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc2501c59d18023d146e149e587f2100c29649d9816602c400a8bee82db05b459944138ee6104a4cfc61d08ed25fe8038863202505060a0897e932f276418d89e492ff0364a97497192fe54ec4b84899986a3fdc6119004863f34244cf829f15460a7c12685d90cbe19744cf8d0920320a840cb8b47063e27b41d1933d0a62280c52c899701223e647d6889915d6184460449a7aa1a2caa4cbc997134e0ca44b1431f9a1209344cf829f0bb20a840cb86290c420c7c99e8c090a620c34983926f1b4e2d8450283291651267e1268d092032195432e865f0bb23dec7b4853120a60a840cb899f2b5a27c42c98aeb0c22376a829c6550542113445489a49ed3451c7c1845d1ed13dee1268d0920320a8432a803b111a14cc77590b9228e458c7079034933f0a8432a88a9133d3d3e7a78f869ddf01fc2244d099a12414c20e4ecb8fc207c41854d4b83e2352a684c417083a2d1c12685d923f2003c684844d0b265474a3f4d09849a176414f8b47082e107432f865d0caa4164765903f0a5e0a840cb83fd0a0a3dec6844ecb849a19545a390590bb24c1c14f841d0a5e105c20e865f0cba0a840cb83fd09fe14147bd851d0df628548f748a99dde3d3c0728ee711523b2a7bdc2a1032e0ff44674f4f9d163dec01590651e9d3bbe77780e51f0d419e03f80c4a0cb17a47c3894d1ef5417e4b2871f079638425a3d3eb04990c965a3832513fd2d1e1938323168d41662ce82ab1b8622a46284a2f853218724c2ca2f011e261282ac5f71429201e28088069fcf0b3c1738fe6945718a41ca4325864a28aa829c52f053e4cf44f6504da1d2439485790499eb6228a81fd13d1dca44c485b90358056228a100c20112d1406e01580371d71406680c851b20363abc3558fbea037555480cc51b0839405e94585fc9fdb3bc41748e9e9fbb483400884229f93097425f4ec79d8e0b7c1648eb69d8f3b8c1628ec6916f22dc5994fbfaada2d727ded1472aa241d27dad1312aa241aa7afc0171ebd3e8e15f851e880f575c2034fa19bee0af27cdc47501653b3e4ba913092ef25dc7674f9584e2304a6dccdb901893e160da80b2954f30241884407a67a101c55385f106213dcea3e94ad05253d9e3288f669ed342e48b18f831152451a7b3c0db05253d8e98185c495b32b641aa4f6181c60f2c35c4f5f802a060435e4f5d98120c327adc02b006a3a7a332c66527d13d5e8e787c101f203dc4789348867b1dc419e4f4b836a3972073c0e901cd3d162f488629e6738646724f31858a0b7c8954f23850e53d2782c5a504b5159e2b389be9dc31aac75740cf819e4db2509c10306a925de509908105b6429a3c2c97720d511c63c284709d9f41d489c82e522c93b266fb82be8c331e0c238454d8c32111c2a6848701893ace2d2848a9cbf299c59d835f163d307660e8e5f05a20ba4870470b86e62eb236cc6d9048e1c2a4a4c94909c938662de8e189d4f044c52b4e8796160d9c5a44de59bca283a740c49b2a6522de45b899896f355ccab74b318c960a4a505cbbf138a12645d0415d96f2282c0ae8b3086d30da45334e7f892a2e5273dc52b00cd364e1a3838c970746ac169911c9577364c7c84a939e42114c805438187022df2385c70b17d928d617d834101891c4638882e50f230b2c88f4711a1220b3c82f451f8f221c421c0cb830a3e283a1bcc38115762a4c1bc8a349cf345ac2298f8a9ce71c9438f8cb09cdf1944a8f4e6d812609e2735c3f9086a17120d9c48f2561069e0d981a7018939a63b187550dbd399e0d781a301893996366852e9bef03fc6fb4e639bae18ca646cc751191290e3b187550dcd168e52185a309da3232730c6ad0dbd397e82490589cb31754217871f0c5d38b67168ba89b73153c6dc4e57a58e23026afc10301fe357c15d4e558c32112270ac77b0dc124ae864892b1c2939465958323140d393ea6782468c33185430c415b8226056a08ec11d175e002a726c75f04b624d2725c68f0239391e30d861717d939163978dd29c830e8c356842e9c7f18cc3bd8dd70dbd38c6718861c9c77296c24d95229257432449584eb238d38e63bd8b349c6f1dec39b4cb1874632c271ac77b1a09062e7d6818b206538ce94788a69c634cfc90b4e2d9452147c5d844efa34a40d427791c49c5326c45bb8499170d09b60b9826c9c4f1d5c3a686de9c471d7c3ac867d0b49388626891b89bb31dec6ec4e1b9752063c4dd4e198b6218ba70bd3a50ae9152e2d284908a8b152c2a284769c2b46b427691a89baf1754392842f0c610c261b9887080af015c184406b8c5601aa60fc4e7183d33de0f98cf6922f19e46eb45998efe1662235ce15122d02be23580ae8f1f4f9c3c7471d80b21c7270ac2a1032d3846312861f0542065c2e24133845a04ca21dc02b087530a62278c2897af081c5eb41d5870e075260cc3831831288e5118bb28133172c04c4e0fa28e113c8aa456f8ade15a45394e0d8ade299a705cf8308a64552704c2e305ca4012687c0dd0189252626e8d0e89cb382427289489c13468c8d384ed2031380687b9197218e22448ca4d439a86414a687c4e31a1d37fe6ff83731c01381e17282cf20c938165a48b330ad22cea701c30f296a231a621cc43043e0c2a6c2c45f08b63e2a681cd851a0527e64fc81131489323626a8c8d234138061bf8a4a9bff) (q (ReplayFast.packedGroup 6 0x2e7e5cf903aa24f4834099947aa223245ca7c8cc0a21723dc880c5a50fc143de97781bea123133c27391849123114c448485ba366114c7d74241a066470c26d91b682fb216c2a9824102f9209e6048826a11f575c2478d5ea07f1abc2fd4e0d9d661252685c4ed207d061e7068187212217248474c899a1606346444db98a0614046dc50f1874232145bd50ef91ee1242874d00705d245d286fc3a1057143660be8558886f008447b8436a19317c498f4e3b9c7626ba5e4c12906d104765e4811ca18f15fc612508d873e42521dac3b50f0d3c0e84681c49dbb3c0c1698edc82bb03940ae50c5971615945dd50af87ee12522dac5b50575427e29794a10665425e1998e65123d3fbe3f08494922b22f427b89149caf48a42d14b0396064b9c5da42cf859e462c81b82cd225526fe9c78e571cc90b564dd89c50abe26fa167c2cf05ce0b5488a42cf9fde0b3c807509597022782849c123129506ce0d98416a11b049407c81c2895b1de4256508b8c2608842fa940b190a32c2844c7950a3d41967cb88bca0b3393c34b4d5f9d86488ca0543699abe0da2686cb7b0a5d339e6738d0c9a1f13fc26146bd8d7a0bfc6874e2989fe4ac224ac4951c51414e197891ea09b19dc2d1503f89d2401a817d01509d645d248fc91f0a5d1006200802097b72f6c1994e7983d6078c0de497580fe51fa413c795024a231c07d8312869b0bec17e834d104e031209ace7912ea4214821907d1d7651a43b4813492eb34d470689749d03100c5d94b3989322ce250cc9691432126451444959d0226e424a89c0a03b282c3429358a033120c20b4f699ed2038a47bc0d511ed014e0298490a02f16943df4ff188be116c79d4975a3ba25d43e991732176546c7794f9f85664aaa7ccc49101aa17e261cc75118710b066fb82c09cf33ce44ba8f8a984f1d3c6134ce9aafe52323dfc4031aed190625f928f0c824fca3c8caa90a2918b631687911cf20b943df479188ba113c3c845dd8bba33a27cbc1ad034203127bdcea3140a51a47e94c2990ca2cf491147bf85961efc614911e9ed304cc3294f63828200827a7c2ab12ea33a27a2c0870c6d3c2674b84531e1136360728bf08f2330a47cf43ad8bd20eb2271c4e30f222ac2271cd8d09c53c3e46487369dff41f488882d322e919e69af869b0cf24c5a1a6c0c5069a3b22743c8c70625389627f8fc89c430aec28f4b4b8dfa2d2a706c1870ba217348d64e0780da043a646d0872aa245d25c0c75919192c8e5c08b231c0d376e12e9294950b46fc6ed44cd950a1332703d08b2121376e8cf84d323592e068548b812119368e8e391a909ae46ea636cf0f1dfe134c7814aaba44a2d52542cc6d155613a45424aab98da38848d347919556137426f879121212e16743837306b62c921b4c369170936366c684dd09be45d26c6d18b09d245ba5f7c74f17dd1c2e3858b3a971f488c3034677a5a225b433b44cd971e13348d584cb2379138e8c3918f09c645c233bc351069e19dc9ae482b905640426bdd3b71665357e5c2855d0ad629b2684ca0f27962bd2655c1750aa5316e539855f14d9313e7068b7c986b1bfc23f4c239bee1f0a5f7c7570ebe278259ecb3d12d92d6623b84830ae92cf696888c095632ac465544d185961efc17284d1223d2c8e27484d121412c1e25f94cf1f9104d60c3813495fb1b047a34ab19c0e42a4165912c94df29bc555caab059e2d62555d12b0596429a537d18b222a0b4c8404a6394de25f424c8a6295531d5c3af876313c1020e30880829547357c15e480390062eb2542c4d323352a061e585c494ff420c7dd818d1e71200e57d8ba3163e200c5d24a59a8fe340a528c1a91241265e4cb8319064e2a02523cab1064e277a502d58b255a40bc26b901c8c37299c04689ba818f186c1a580c7058115662b98558832b29fc5548a85032a2aaa501cc4f18b63e5c7ce435d86ba2c1c52349d5809a17a480b497181ca24da2c6c58d05c20b247f4458da02a0b1c88d4035806a00ac750407d80fa1632459c1371ec522a60088e2490bb03ec19d47078bb20932216c42d14a11b9e0088cd88c8b14147b046439f1211748a64441888235ea216cb2310b90c7657e831d16790c7e280842c82db05b4321831f0f022f9c61786ad267a04fc09d86e70dc222a44ea464382da0c7c3c082a1032e1c1a0b6c31f0c860934322831f0d760a840cb86550cba4fac9f3829f02da368c46f862903da07941d08a43278235545028bc9037a279452088b682db09342ec91f90022003414f93e727d61974322831f0f020a840cb88b32bb61b849e0898d166a1aa431086111bf2105c66c840f02da0f342c18d0291670c7c35d86552a3214740f681e5074228140de95268c8b0c7c321864491530d0c1018647193214b2321c6ad17ce1e043708c2f0276275432186712b860932321c64303dd191618f87810542065c3228707849a19743c785d91b4647e414c829f072a0e34007801102e61fa43e187071b19191618f82a1032e191412688a91b464facad648a9849a191422685d927d622ca322c31f0d760a840cb86451b46195481f829f05320c7c35d8645049a1e04150865d0bb24fac9f391f911523d3c007801112e21fa43e1904d17c209cc541464594060aaa321c2a1032e190c3228c6a940b16746028def1aea013430085e905e2) (ReplayFast.packedGroup 6 0x9320d0c3670342048a0d6c2491ece0a920d0c79906ce04fc0d08039033a11b405181a9035a0be60cb83330746231c17c852f299a4f1435b830120a50be61998237299a247a0d6c39f0a5e04949e2801701ea29c4294893e83430d9c17c81a10f2a1c6a0d0c2f90f3238641b3813f0f0e0ccc0d0847724ee021430e8173046e14bc82990610696548443a41a19a3e4f9c28d81a1035a15f42978795253a050c22287e9271e1af47cb82870696327a17cce1906ce04fc4df852f05f22fa48f391e908ee243c2ba929d07ee118c2484be986ce0be44df852f073e2b9c20b8f9707fe29c61fb893e85f304fc1b38799137e14bc70c851b0f0e0ccc1d182f908ee105c1fb93c70c7e2d549d282490eb2217482942f986661adc0a18e1927ce04fc22681a1035a15f494e86bd2a6e0be453884fb141640741be874722ea421caac8efc94e3282c80e8c8d06e62a5a4dfc79506cd24fe14a80dc8f330d9c091813f06ce4f9c8eb8e190d3650b43cc84f701f62fa414a8c1927024c223ccc0fb024614bc09281a1035a15f48d48143018a29c4a7d4367827e0d9c237809b0822119449f8c390f32147c4df8333073e1dfc2cc847e927f0d9c297809b0bae3864a5c81cd1a2a24fc3cc832b0a3e284e15e8a13057524fe3c3879906660e8c96d479981361e121b3c13f032e24fc1b38799231e18ac61c877f0e6e2324297824918e9463e2978e19127e0d9c081c32b073e092c14a83bb0a3e48a415e82bb1f42006c00b8103027a1fa406e83550eae54da3ccc52f027e24fc1b3839f032e1e64311862b0e521c844f08a87852a552a3ccc32b0f3238642c3832b04960a5428f899791aa0aea3ccc13f08ea0e7c2c08e79041a38647d0824b0a3d0e6e2ec839a86cf065c09f893f06ce14bc3c285d924da0914969837f873e188c61c877f21290d9e3c285d923f20044297813f08ea24fc1cf8197052a091420b933d07ee0ff427f83670f320af42e2858d0c46282c1bf837d146d1e6670c86f9299e1ca43cc43678a7a2e7415c858d14160d9c1be8a87132e1bea49fc52f127e0a94830841709fe168c70d493fa31e14bc09f8475054a092c1249061082e061c9ac84ff1c363f4c5028ea314061a1c5bc85e9161a09d449f518f8a5e0a9483091a913da386c20b84ff0df542be857837b06e22a5a857ca3706de292a4dfc9bf0a5d419e07b85189fdf478c8a64f73a96610721aec35d2ac93c0624782a49c77352c1874b5796ae45ca718c613297e4bf25bac0c701c52b8e8cd82a4888f141420b408381062f342fc413f888e04fc0914a398c264bf49b68fa1297d1c4e15e82bb02064a0a223c633088e1dfc1cf813f285e26440cb8a390bb247e404d863128fa23240088611085e1cdc389824b0d72065c2ec929103be161420e85010ab128e622389910c66147c3c2832b057a0aec00d810325061c6e3098b748e270cac94881df03c209145714447888e176431891f9002251f409f89910e26092c2ec91f9002251f44c88633048a0a9438d8f7326020afa389c9ed06660af4a879215147247bc52086870e251c6e11b830b03e23dca223c71b088d2fa61268bc9846e0a9238dc5d7241a0044318861128fa264428f8b3d057a1c6c3e592231c751c6e0cb84111c19111e09f851f0f0a478419987850a3e0bec4c886330422111c38d861317922fa415f4bc9874638c238dc51f132218cc59e85a30e360afc8f781031792465a38dc63318724a0c0f59594888f0bf417d83a30b0a1ca421091650e362cf496882bf1d92006c0818c57090e111a718c6ff06924de4062471b87460a449d08ec885230a449b640838106419c2fc413f827e1c6c6d8c03927ea049238dc13f27d6147c09f93f5132218cc15e82bf262a51f42eb841d0a5e1c6c500944909fe38c238dca7109291af61d191d714de14bc82987930d6e050c180d5370d7904fe319813f041a1c6c18049779b623672180c633041a0c048f38c390386020c7f74301a31e531420e852f215e105a09fc2a5231e18cc4bb8249027e479c7b985d7092a3c0420e413f86660e94a6287290e4204fc7cb828d193e105a09fc333074a0bec09f83010286247c2108e6f083125de152918f27ce26444bb91a923571a6c8eb51a9846e4cf24bbc6070a5e25da8c7ce79231e1764319824b048a2e747b982a4a31f39e44c8918f0f0a0ccc1cf820d0a7a3b2428f518f8f0a0cac1d18633038a0a94124918f050e108417e851ea31f3d9c24a4f01a0c214ba704d07b2aa245325dcd08305be463a3c2c785124b3c045dc89251f752ee616d82d91f951e163c28e0920f60b9c7dc4aa98e9e2aa2538c52f07ee39922b2ca710aca2ee2767cecf20d546968f2913aa343175c20e519f990a0d52780c2dd05ae0b7c80a4c6d98da3c028ced2b3048545fe121824c8b1b1634a8747138e264012889d02908a63cba7e2c4171c27502c1264bd99bee0ae23e5c7cb17b2384c7e24fa79e523ebc26d8fa6a18b536c8624f0b87fa1442748cf0b0b563a4283fd11322fe0b4c83f519ba4964ac4149519983ee1d9c3f05197a022420c174918ea32b0fe4326848a9bc3039416a417182e2021a426c5b9109a37828c2d165057545ae30783a1242a36848b2c3a305fa10ba840d31729a91d1e3a38f928f97403c3e59080a2871f84246864d0819442e33d81072215))) (q (ReplayFast.packedGroup 6 0x197420e841705f201a429583fd1a5e0cca034c41d0ac6057417c86250c3e18a420e851b0cbe19741258249053e195418486bb0db61b540c381ef00d2048c3ca8db126be065439a8baf0556509c31683d7103621fc3008e7109d239f2316c45d08b631da0cac1971fae52ac224862d0ad207b40f29199038622dc2ad819506de28fa2b4c6bb12ce10842f08ab1164631b454284d110c63bfa034c069030e147c914847f1fa63a8c50282ab284e25c464b415d883a05742b1c32f0a5d057617c8629083a146c32f865d0532092c14f8655062a26ec18486bb0db61b540c381ef25fa47bc2b18db126be05745d782ab284e0f64411881b0fb221fc3008d1118fa341c6b4415da3be3bfc22e815c8ac7158c034c735175e01a41c545638a3e1f0c23f93f5147e3d3a184c41d05f2189430f865f0cba09240cb908c85f3105c1f4841d0cbe197414c824b04920a7c32a83090ac60cbc29582f9024e15a45d68ac5145a2ed41b788e68ad31b5436d844d062a20442b481230f2a1fa41b9868910e21fc437593d516f5204628d856e85f30a7c5a4841d0ac61b5436d852b065e0c24313844d0cbe197414c824b04920a7c32a819716761a242b481230f2a1fa43f8838d257a3714878922b05f11fc633c8be1170a45d48c890c31ab6421a2b4c5692452147c9ea838d24563f222b4c1870b463f4c8628a048ac70c2420b841d0cbe1974124829f1af20ff448f833308d60e8c0f3442b871a3882184c41707d2107428d865f0cba0a64125829f062a50d46308309065e14ac36d8d7d0ac6156c70281270fe210ac08593c70d362c8c26883a9101e1ef442b8d090ad22c0a3f8c56f1c09158e36d81870daa146c18a8563024e15bc3f8898b1b9612fc2d18b2318da1a6c6d88c1317062e441388e068fe30e3415d8b850a3e0ea46f3810b0d9f203cac392e48adf287c5d18bad15f620449c545638daa1b6c59d85631316372c25f87f08ac70e3415d8b850a3e3bfc6d891df08ba2a4459b86891a9510ae2d19229097e147c6e5838c8613437c1258c6126ee061c20e851b082e197c32e8249053e195418a8333123e14bc09382ef07461adc1fb84ff094e37f43759117085615bc65585631b62340c36783091715158e2d1856316f910ae093842b21ea31b46d88b931a06496a215c70b0855445e32a855b131613dc5c2842b21eb3f4c50295cb1ef5437e20e8417053e14bc1fb88b686ef0ddc97d47c3a1be1f0a846c52f211a0cca2b1cbad0ac62e92528c0b300722942540c42f150143be5a5928f098238dc2bd8990a18b3a8c23a91cb12e2280a08fc19f023d426e1d98102885710ac5d646458c1e1914217508384ba3d82833c6b502b13ea667a82fd24553e5e1e083c323253dc650586831c353dae2178f689dbf3c4c76f82d31d8137967d78f7105a63d0a579caf32339313e1e488dd02b129ce099824286130c245a18563166529b68628a6114e6158c536456f989e38142b78de49e8b26ec24b8b949e1704949e2906698d3237461f4b7598d22dd275ad18b2302136c8074da3950a368a6f4c1230b452eee7a38453213525fe4bf8e1a977346945dc82db05ae42a25bccdbd16f2475c1d081e680ff01fc2a54a7fa0263eec7f08ea11e42173422b46d78dae29fc0c682d11ed51b5e84182d1222d0d966f483650dae1b44217455d8aba15a45dd4dd18f0a13dc8eb4d2f874634ba6ded2790f09252628d89489af71d346bd4d9d81b24cba359c6b31e151efe1c193088c2f19343df42918c2e0a4247dc22311f52f461108bd0845f08bc0cb4bcb87422f2a25ec5b1097934be3be8d2e939f087c4e749fd844627f2151c5d5054535ee3ac8dd09a731d8c69c4c5b86e636f25f4cd7b16752dd662d8a6686cf1c3c70d8f4106cd0dfe6a58f9285273c8c5ba41039b3a026c08141a188e61072081c13f1b3a0f7c23985d717d206840cb8293073e352412483bb1d6a048c3e5860706fe38640814eb5a3ce0fac0e24827a5fa166468a4293827e36741ef8be91a920924199813f032e175c23983df137e0a941498123034238743098a23104d387661488278c0e1f2a149d1e7038a0a4c30988269b6b2a0c21b4d9d834210726a5d0f504e2421a6a4c785299a475a64fc78523fa475a5f4c1a1027e2e06237841c96f346ac3c24b0d9a962a9a541c3fb21dd1c3e560870f131129c623b8411091525de4bb8db51b3929060f481f11e8928f66048e3a937f30e4a5c497f94c615b4505493f9e563ec426d8fa8921f184ca4b48a59d6a3aea3ccc39f187216643bf833a8d7b23840e1436796f228145868fd30bd20ba4343897f1d410d8e11d8292860347bc7a08a82834304fc1b393e7034211bc23984112712180c297812323d203ec07c8519271e070c3ab875f0ec608345d391d683430d9c0d0812285f315d41fc841684c70dec52083631479075670e81f115bd068609f81a10c56065c2c0830106ce098c0d4813f0146067401c82f9034204fc13183670352028c01c858118724f9c35e81d52b751af698a91d7054a49e445280d715bd098e0cb81a1027e18ac2c0826306031dfc5ce873704922e042974263834204fc2c091e923ce309c61c862b0c460d9c0cb826306660c041528237062614bc3ca8c751a921112180cadf0549098e2c091e9184e4f9c8eb82a51c3a49e433c826328aa) (q (ReplayFast.packedGroup 6 0x20f40c38ce710f254d4473928c8dbb141c29643ff814a02a4a0142fb8666231c17d8415123a30741288900878f2f6455181730e06338c1aa4161816a0336150945e816b092c06683c7016a0cbc3bd80e901d60584a718c230a3d058607580e90542147c4c88aa2816b0f1c005824b053a092407480eb0666147c6fe8df705f60bf4478829b016a029c0108c6d1c3a14bc1ff8532816b147c19982fb0536058404482a1016a00f436e841d14ae2cac1b88b4f146212ac22d93228dbb0ccc17d829b016a00f415086dd02fe14bc46c8371082e0fdca81836f06cd23662c288b786d2465a388d0b1150a43ca36ec2a113223b22255d0e920f90f1e066824b116e0a74197877b0716092414b80e901d60f1c11183411bee2a8c47887c30c921b7405080a708e6236431b800909551b761508990878f03ac07483c709ea1aac36e84730e211b761c586dd007a1c4620e8fbf0f610f1e1c586ff0ef61b545bd94af272e570467a8077078e113405384730e6a188c31587110a56105c3b283cb0cfa168c4a285c48e231aec06f852d0e2224bc7b143c787161bfc5bd94af2b8201dc67a93970daa1dec15080df29d61b7472a803d030e1cd4ac19517146a14ac1e38c410b462df40cc84b9287a113c02690cc946b53ac69d84ff123f168c5ae48b7819a092c14e8249052e03a4075838b06661bfc51a88650e564e04a44875f123e22dc676847318a6251245bc38b0dba00f420e93930f611b7674780b500f25702066c29d15ae03349958dff08e610748498b5c819b2b5c737822305424cac05080a7019a0cbc36e86d504920a5c07480eb05262a8c6fb8bd915fa1c0c010814106aa07a4109852c819b4cac05380a11cde088c04483150666478417d82fd11e203a407581611672033415083cf116d39be1258ad70a3d3966124891e9caf02a44994e21a70a345460940cd8a5e0ffc0664933841624ca70bd0c11df622ac8424e078e561c8c31189e097eb2b745fa8251163d30569c285d719ae345468c45ed8bda02da0a2c05902891c460c3819909721c4454d804718291c463888ce69c0b1de45eb4dfd85f60d240624de78d5613d262bc6f3270a1ed2066c6370199314e2978c59114d17ae29795210a65140e2818c528bcf179c2f590d490d321a42074935884216142808c568dbf31c436f87c3002e24d26e6ce3d0bfd37168f88da49b371cfc3654d4b8b3a30c44558d169a770f2c206472d90ca4e7c20743b58e5a0ed2690c04d1dc92ef6ac28bbc9a1345248b882c322391b3636692309a0f016c1264ce39ac22b6c2de8aa2997f44dc89f84d7226131de10f805b004131b60668b3898bf176c1f84c41997e34ec1b44c138016467a5facb3b172a2ea45338add248a4b0a5c1c72b17052ed62ec947c97273bf477282c91db52e0e116859d085e2e0a5c5c5d90c612e0e3958723175e0a2c7b44b718016232471b434981020d2475f8ec896972aa428c4afd9bee2bf259cd4e11b3528c6a8a8b7086e329145188371151d29161b7837b14892cde3f48ccc916f22dca8a8b6c960738c468a4afd9f42533c3e14ad7853a0e52516c2a114592a362a8872324a12a1e5cc87431f152a1676a874321d928b692a91d493031d5c3a68e5892e3459c801818d1f0d24aead48f3112a50e3e9d2838e924316e48bf48f39d86093245bcb2b2642295a408cec51e2d195e89491c305a6428a2b7c633285e3c3a2b4c5d728f90d9e5568657158108060938367040a26620ffc1ff040113462f8840e86cf049c4ff428d976623ca0d8c0b3036224820a1c6250c3e3734697406980d2050c35d8331083a105c29586d50db61344125818704924f241528367175e1cd414682871cde1944023801700b24d1424a844d1c36168c49584c30982372c1c58e67033212e45468a9b10c6046407285e91e350d9e0a1841d0daa1b7403484d104964f2421782490db614ac1978331082e065c1b38c390e6e1be437f8b4b2b3a0aec24a844d0c5615a470d436786620a949e482490e42108462f82871cde194400b805920ca43bc24a844d08ea0d9a268c143083a14ac20b833100d23864319938509a20e341ca83a102e60924152924b0ade20442078015002e01649478e671c2d20467b3865115ae2fd22b7c4691882123c67144d180d2050c20b841d0a561b5436e8811270a18cc70c83e90db6146c197833127920a9445b856f09a21a6c72b44d18a3e4f1c5919345081e123c965846d15620c2426884e90e8e0b522b7c56f167522de9258469091e103c00b805920ca0af428f4811a70a17648fc862f297233f4006861103ee4f7a0a1c41d028601a46e9871f0e4a17540cb852f0d2e4dec2de866b0cde204419982ff0f2622e4658481180d2050c2ea852f0d2e16f46e9839f150e2592320c45d08b62e420d3c64119d1050e20e81a700d2040c39a841721360a949e483330a5e1adc0a1906109fe2ebc70d828d0b46048c0cf8d208fe34594a4b41a7883a01a470c87f10f0e20441c6839504920a9420b83a10a5e0ccc48f86b70286418427f83431c36038c14691db034e06ac2d1481180d2040a3f8c06921350f4e2e583d28e2324ac4c085a28c5b3e545c8456394de1a6c3e543098e223bfa17fd09f0a5e0ccc17f851885f30fdc75941fd95fa3d220cac99916722d120aec1fd037e29f2034c197053e) (ReplayFast.packedGroup 6 0x2c74e91cb0542037c85786230c56026423787210e52061c20b84ab07960f5c2e2881b03ce21040a28652813318ac857851f089a309c61c8099017625b420884770b4618745338a1f022629fa05dc11d212d02de033808b016a0184499824b0a3e1f2c299832f016e15ec14e831514ae2da459580c316b902de3bd8c39186a38da045c0b500c2019c14b829d0496022c05b851f0a3610744998e9d054242bc08089910e52175c05d41018a3e026445b40bba8fa18c49419184816f24cc14e90af1542295c5a78a070126044c79040998dfa155c2aa861d1679022e12580b5053a0a5c033806101160a844c88933062a02642c2851f0f9602dc1978996816f1ca415083330a5e0bf48b284210c6222e4a924099926642bc53e91cb02ca465c22f89431acd022e05a80611266092c8e592d9053a2cac53e8297062a42bc52b83a9102605945508a070f8a36140af406180ce02d404c80610b02331a030c0610a3602d414e80990492019c74e808b083a106c1ee851b07161bfc3958623079602dc197864918e2259c5e8801f181d02de28d83331436181a045c06100ce02d414e838b0132092474e851b0dfe1cac311862b0116088c6828333192a4e4c1e58a1a8117146c1ab82211a0a0ccc432939280c30a7405b8a4b016a0a74124829700ce29f41ac83150752203c3de80b701160e2c04c8e9d0542275c47586230c56299c030811911ce1f34535812f1c0e28ec45c832f10ca399451140b7816e092c05a829d0492022c033838b052e026474e91cb0542037c49189ff02261cd459d80611686158481c903b1fb23ab4343804d1c7a1a2a030c62b0c461cd437980611b961194aa58e06816f092c05a829d04920a5c0338a7d06b20c541d4880b0fd6204c3e2880f0fea1ef4045838b0132113474e91cb01be1cd4395862b017602dc50f9261144a1bcc1c7806108ca33346e5841724520ff43f840b786b20c54089815b1cb61f340e8812d025e4dbc031879b0f3e47ec42180b7093e093c404930b0f62414c56440bb8542037c4818a7913c62b044e4863d1cb61de45eb81d7025a04ac0b0408b849602d40458a56816f0d6466680b7054e51a47e682ea81170a748e5808b165502de4358fe304e23cb2045c315053a0d645508a7d0542037c1d4880f10261ef43e28931125a281c5b5811302b6396c3bc8bd701161e7204cc24b016a0a74124829700ce3a7418a82a101321cac4c895b3016e146c20e841b0bae51f43188ccd0b7e18448b28f05017502de74e87352b6608648e583591d3a56cc39a815d02c60a84a1789910e46551c0808b0913ae23ac52583a9101e215c0cc8b090e6a105c68183e907ee02dc5358baf02621a7427e4101812604044ff81132a0e3caa080c09302ba0a84a17899106b20ea44078813101a1ef43e287e71cb639b43a48a2911c6093c1098779199a1e5c512838f0aae10fc13081070201086674e815d06b2472c0b241998bae05be31886111e09059615080df14c22ccc5078b8712762b541d481130ef218f440788131016196c5eb87bd0f8a1fac0eb812d0256396c13f806308721e6a0b1c163054228dc54b89e315820594089877908be54b45eb416585422a5c4f184ad1581058e15080df14662a4447c89df14ee2abc1d487790c7a203c409880b178e1ef43e287eb03ae04b40958e5b02c31e9c13f41018bae327205dc6df0665026612580b5053a092403383590e1a3a748e583150e6a56cc0ae8b2b0752203c409880d0f7a1fd43e287e7169e295c55080931cda093c10c8ccd054e281c089815f1cb60bb478d81931e5a3a0c2b586c1009a058c0b289310f12213a033c0b5053a3a7412582a100ce002c4998dff2656058404c841d08de0fbc2eb919718ae2dd204cc2a1016a092c14e8249052e019c4998dff2656386428f844d1d3a472c06f80bb030e12ac1eb88191046206c8fd87a50f5a2104080809902de11a42c385b5093e0bbc19784790bd6149c7bd8bf482df12ac8cb847709d6187427d905106fe2a1c38882e900ca3aea04cc0df13c6385caa8811301323ce20b0c24b00ce02d4995844d053a24cc6ff82491d3a472c15080df02c21f2c0b7818709560f5c41187a50202205c75d82e91df905be005846f07de175c8cb8c5718f5058622689331bfe3a748e582a101be02ec0c384ab07ae208c3d283cf0201051623c849e82033c847e88ea1009a578a05dce190a3e11bc2eb8e210c5e26fc0e6842b22ca2dec3c34067816a0a5c124829d1d3a551c12591cb05421d4c0f180cb02020cbc0a293850fd2019c20e84170a563622033c75301a2078c05d8b5d02c2389c0338da7199d058606f86d50a5a13cc28c92292a6905161ca8cc708de4caa080c395198e551c3a980d103c60e3474e82a10666330c3a5932b11fa0ed4080876108de0112080c2b10ed6219458340b5849602d4105816104920a5c0748101028a0f1c28f4145801603a404f80a50152082c15088c711e214240a3816f184e2644a77410181d20a5c124829d016a0584386809f014a02a4105824b01be0d640dd83871b924f4c17d86bb065e1dec5ec83ff030e066441e84b90a1e107457384170daa05140808a010b46395444f943d1032207c40d804d1092221443f88ad173e433c85a89ab21a1143e35d80df165621e428786dd09e921e60cc84b90056)))) (q (q (ReplayFast.packedGroup 6 0x42d4771802d20d244bc2e685e9023204142fe88811042227c88f8d4d225e00b48348001216a3b8c08c85cd0bd204142fe88811042227c88f803d05ba443c085851f076621f48fd937505de0ccc028929f04fa0a944128151225636642088b21224227642408465224504167718151225600b48348001216a44bc08c8029009a173416e910f0216147c1d980510caa0a9413e89290fbe47ec41687a3104221f444f941b223e35bc89040618bae11943184051a25e01848908001216a014406f85e9005a41a42e68ee30b3e00a4031893724d61e6c3d2865923f6220c9ba946702720c6c08240618316447c2df804100c1062e06f8001216a00b48348d991dc6018428995591eee116c0c5912c80c300b48348ff31b320b74030910e8b7f167c89584112b45167e06f8001216a44bc2f4802d20d217346cc8ee30052013403187a5110617fc43086bb00ce443a289c45d01ca556212fd38121c1000689780010506438413e802d20d217347718249221e0a5414b82370c723ddc2df827113661f4c3ea87e310fe097c2cf85ff0d76144a000c0011fe600b4834824905ba443a000c6391eee00b4834800104e2438428bc79528a9143e1c187c080033b8c124910f0c723ddc287802d20d244bc69e87d710421e8c9ad80008a1f18e428b8f7680034484287912b02ae0002287c02d20d244bc2e6876f1d86104428746499eae147a31cc02d0c7209248eb463f8d5a385231cc249221e00b483485e705ba3fca2f3c1b51b323d5a2dfc06f00da448c37490e0805b00b49f58f76805b44bc77182450496443c04d911f27ce3fcc0a785cb216a01340164145849605122dac24b0b2309142b5c42702d9159634f84750e6a4caa2abc73508de18ca28bc0e51dc5144e07288ba8a1f249c88f450993c234ea27ec0e3093a4cb40e344b98b1a12b67f39511200912a650f8d651bd50ec694e8514824f049c1d8443f832e004400b93f5120d10e687b81c487ff0a94144824c843b0874152824516610f7628180c4878f0a7c19943b58ebe1d9c6eb8c38875700bc9ff89b2871f0a941c3c33117390dce3c08212869b430c82182d321650bae6cb82ea8627145c289874f0eae155c211430791421b1c36290aa86034a3c266417f82fe33d46c580c485f715945c442c1860e0b02176c34d15450bae0e2808b146d09fe89a9137227630ec8984261845a167410f8e4a84330aa46ba42138dc21a9c354846a83f310cc23b9353232a0f742b941d78c222c020e8c26919990666921801e831706dc07341659666081c50741638ef6243431186e282c31aac45a415fa3da45248ae84cb22c10576a7f905882b730348024145848a05b209ad36d0fc104b62c081c4820311bc4df4053a816014c12140cb89fe35da061c5e72a1246ba05bcf0d0b563a4a038c993133a271c038896e816b2e644528275195d007e05b844d00ce0cbc14e80610542037c9f3801f052e02d40c180a91b9e0bcc06594c508d215f42c087e91c3219e45f0929d0602061c184907f23be249c03780310b21007e03080b700ce0cbc14e810b062a0d6406186230e4618ac3958735052e02d405492ed033e373c97880cb003e21d407e8125002624346828baf0a3632645958a072abe0ea440787bd0f9a04bc577401f9b9e02e494292fd26be1cac391862b0c460d64085860300822804092801f121a34145d7867d15023c2c28d863902022cec54b8b0b16862d045748acd09520aa412890dc820304b41508135028a040451441458ef2505440587eb028a27a492e89f6828b561c5eb413585422ea450f8afb025e3812096cab713c6239c55e410191ce2ec2061c2a11c320e541c6869b01524bb40dc819f052e373c60a8477019618fc30e8cf4816f019c03082a1025a02dc74e8297265650bc080812304164cec0e195830e422dec06140b780c202dc72e412d865e0a741508f4b2a8e3a7414b932b13221a6c095820b267607e4076958312ea2ebc72694b3082e28b2095c7c1166d0406a6285d716e1030e20e8a2c816f082c07480f51835019e05a80c300ce0bcc2be80610542160470c929d053a02dc14b87950fd2531419982ef04960924226810102563d041b78b3a82572a5c1b98ac48203037c080812b06fe1a1c3448bc082572b1c6464101830e1c4409a84fb0202414208ec37f0d824142080ca8704e23aec967907c81870a741998061052e092405b806706b2048c3ca9345257a4bb40cf95470186040407d88fb1af6010443a841d1a1e105a080c8650e5a1ff2061c1231b9e551c3ca87e925da0ccc08583150542349423b85750c224da418982a701f62aac9b584c3262a4e1432994f71f520a343b68b630a360bb43fa87f3101e22bc44d83ab165a1a4c59740bb81523d5a05bc06701523d5c030406780ce018415095471d3a0a741248297066618cc4c880b504164cec0fc80ed019625d43f4931509ee21943968d812966105c5a7853117b902d6091806080cf02d4005806100723974476809f053a019c47840b59e96018204ccf2112723ce2045c08b2722062a045d00f1f1a06348c34067918e0cca030c24b016a551c14e824900ce018404580990a3602dc19980bb083a181c1ee851f254a488c4878c288177146caaa80b78016243427a4099816a018414e806701160a5c124824b016e1f2c28f844d1266) (q (ReplayFast.packedGroup 6 0xb043c286c90e5633ea160c051203e3344227845b205240ec47a807b184a120c39a88510e52152416091d681833ac43fa903c80a33ac43b0805100c240a2028d03d01363f2c0288d3d0fae1eac4db8f2f083e1f32028d03d01363f2c06089b71e5e1d8413882751fca40543098283288e0142019c06f004a039401991cc8feb092c12480c11f9510ee54d800508751d864028f2f1d6240f43fa80c11f96092c3b047f585320a7c81e824504923f2c2e687f52046016c3a9832520091fd681e8eb1100a3cbc32a945110fa2094a35847908f61fd2402c8051f9640f475880250542195407288171fb601342f480630f361e948fd8883046a1804125829f05de1aec4ae9004902f205c402d03d1d62195406080e51aa2408c2fa8233a07a08cc13882751fca40541248283200a202441642338b9a33444d987d70f562084493901f0f9a119411947cd811240a4889880501ca3ac2119c5d7043e184403086350cba233c3e6415b84fa037c01640c19fb603040ad901f136e08ca3efc5cd005201348ad87df290908ce0ad901f0b9a00a4797911301ca24dc32a8060818300a47ed85e90b9a089402688431e5e039449b955722b6018c32a8fe504ea1e6c309901523f608cc13e94470181210e7ed815b136e407a0adc5e9009a1e8c289823504663cbc177827d108655445e78863200a1aec199815b270209bc7f24843809a17a43d1823304fa144c79785cd08b640ec9c085651fca4054137944f22b61f7e3ea849b12811e8e02685cd00521f7c8fd87a3104221f4031886f093620e2416c2c50001205e1228fca8feb23d481447f3809e25849e6435f81ca4b3a047c985011e0d7c4c147f18266014a3f1c0e51b751f4e8838fb304e242aa3e6c77d0542065c958805b0f72191c658829912311ef63578c5c8f4f07ac0f181be8f3b4ec4483479787160e4c1cf8bae8ebb48c44fe933c8067483c412804f08f600cc1f94755a5620c32189c021001218dc52f83128ea71e0467d44d789ae3fbc8b444d78ea6457426b91488ea7478c26991448e8744ec89b913122121edc89a4717ab2644fa2eec819127a206a212c74f0eae1d7c27e42198bba4af42ee89b705561c5c10c84250e861d4c26b8b1d1bba02244db8743156a086438b82e50ea70aac0448ab50ba637cc69f93c91ada037c1378d4a8e8717740db89b7055608642ce80390e86092c6e38e7d1862494c5e7844f1c911d0e21285dd136e0aac10c83a3073e135c12593c1163a27b46d944258bba02244db8743156a10944db82ab0b9e06dc38b821907420e7c12593c12792037c3a98c2b180a50146004425936e0aac10c859d0496371c73e842518611d0e04489b704ae08643a18001059637ca3a1c089136e095c16982e51ae9177604489b704ae0aac38b82190bba092c9e480df0e8639dc6c882c91b7d1d0e2ce87430eaa30c473e845b179d1d562e784e90ea60b245fe47539ab216723a1c59d1b8e30046e184e90e8517764db808904ae1d4c10c89b70112095c3ae87550e6e177238bc7170b3a08b43b0c9b702d917761d0839f170a177238bc75505421d8410c875d1c5e1cdc3b381f70e2e1f8412586550b3a0e841cf8797089a11cc1558069284e228c5828dee8f2f0a84a59876b80d257823b0c1b71f3508669f282188e9726dc0344219991e4f7410c81f702461d2c9e48dcf23fe10723a5c7950542255c20e42198b3a08b410c87c727ba093210cc3a323d61d4c62f82ab0e960e841d1839f15da2c3c8f782188ea734fc0f6839f036a33323a5c4dd099600e493e93c51ca51cce55f8ac48e232ab44c4849715650d3e0b98679069d0a46245829109191bce141824c8dcf0934214816c823f10cc29340f981f2047a371c77f0d251b7689e8ee50e7a348485b46d59de20b4c76c46c596ae44c234fcda51d9d0ca615087492a060ca434e416f854205ba34ecbbd17111a4e10783be8d1707f47a142ed83ce0bb20bdc00b02f604da32cc02f04e2507a31cc9ad1bb10186308806084ab095443942c1818a0d5416080e283b718f40ed45e78e6638522dfc8a716c101f65e6807c8b3f1d3c17e87c2865b1e0c1968bfa8a2311d4397897918c250d430693bd075b17540c5849c868b3b0c99f805286373e64a46425f8dce48320facbef0a21062e3078b3e8273176c640412b8ede3b0a082c5d5039a52e45f68dd280a31fa497e8001058a0b4402882a50a1e056a060c0c106fe3e4c58185130bae0c22060c22d000200b416282d100a2490c00f8bf280a3184c1a28d1f26da03b4105820f0256007c802402d854a0ecc1264001805a41a400090b5225e17340288ee3005201340608f7701ca578c289915b126e1e6c88f827104ea19548fd90e1223651bc2ab85d704fa209c15240c181823fcc0169069225e000485a85e91dc617342f3911b020a19542fe929f110609f43ec8d3d04de097a082d12f1dc600b48348001216a173409c929f04fa041209cd12f1dc603047f9802d20d2000485a80290bce446c02680510b9a1c5c082827d091e24a41d687df04de1e8c87080632b764a8424c837d26fe2e82082c0c11fe600b483480010bce446c02882a527020934870833104de040c55040c1805a41a48978001216a17a477180510b9a042c16e910f0a3e0ecc08281f50f361e948fd888328de03042fe41058002) (ReplayFast.packedGroup 6 0x208419b8219123a2f9219bc16b17e230141718bea842f0224487876082d70aac68f824b028a4f2406f816b042e30146008bf904e6095c1618bfc842f0aac12581452792037c0b58d1f0782167410b802b009a0cdc6e18d471b3e3194139825300c6095c628879b1ae20864a1d8788866f0aac68f824b028a4f2406f8cb30b3a1aec9e093e51aaa115419b8dc288ab013401585cb0bd2373219bc59d07420e8c6f785ff1ad105ae68f85d90b3a0e841d1839f066e11546f78d691b8605ac9e093e51aaa17fe6658d95029e0bc44f544558b3a013401583c1042e0e8c1cf85cb0bd21cf454d8063089a1e6c3d286311322220c30286110bfe21cc35d868102d6371c6d793bd08aa36fa19bc59d07420e8c1cf8c0518022fe40b593c11aaa2ff4178833714f524762e589269233144c68845c18b82086464b490f844a09d451f490b8baa2424466849c920f0184545947e920734741eb85cb20f123de47b848c89db2aa464342af84fa24a2060c0c1055e13b426a91b89203139460f894909d6470a47ec465084d06c64fa88f1036123e679090130fc63f42475d4790e0a49da471d55505d5236604f819d118e23c245dc29d07150a0631e82808e731ce46cd4711865e245c5bd4033809e00ca1b3c36705421c4245bc9db24460af225ec5bd097922d664d8bc48feb1cc43fa48858432294200cc01911091ef62e187bc818f1d34063459f8ebe167a249c0d5092522ce30992ba878b0f147cb40678542019a403c757100d15363af854c915b52d471d48a58c1a45aa0bec21f02f90c7e18f8cd89143002c459489f8742368244dc5db1a3512f62e184bc910b003454146bd80161af243cc5bd230921d6111910a8f7b16e43de486b8efa417a063c759018d218610c8f5690af1754739484f8542019c90a92ab0c5d2126219825a88871cc4397901080ff112403f8442902f39fc5d447cd927e1f3400384d51f551f3626984ed1e4d164e2698ea8841f3f1c1078fcb09aa4282107c4d309da3f0a076c08d04f5033e7c88f511f163a3479c87a328dd019e14b80670c26033c076820f0c56373c56b420fa702551c0768613288e4bf468a8d1f0f9a007c134800f002a310c42b40ed852e184c134800f1a3e1f34994801f1a91019e03387cd0c2651f48d085d72576205c076820f10921b9414b861d134e164c5a74817852e4e02033c29700cd09b6add904e80cf019c319861d270234542eb84770c2609a400780670c662b2c9c0826d0f9a205c1078199072a3522402d1d90b8a08fc15e4067900a213c033884925fa1f3437f8e370c2609a400a8d1f001e215a033c84f0f9a20143098269002a347c299886128fa50bc2ec824300ce0932430c61304d2020430e924d25fa00540078d1f27020884315954708ee1044033852f1696215c4b68e3090b3248415e48578dfe1cac48c8851a6520932427c7cd109218fc69b87cd2702201497e85990c2609a413687c11092003c994884f29921e12427d547061d21263e68d1f003d20163e688050746007c309880504d21cd4718808125fa0acc00d800f0c3a0e8c1368849240e105c39487210c2608841e585c50c5616144e98b7290931f343948c7890872aa446e8530900b347c30982690036003c39a8e3104da1f343e082bd0b6247e400f878484db184c4028297270209b413487952b65201614b8804902f184c95d954e900b4e041058613044218cc3f48d1f26da003c00a954f07d6241a3facd1f12ca19c41438e308f9b0a5c0c485d51a2a1f349bd8b028f9b08842ea877b0c261c7c62783c902662c0c134800f003647e4a8c832f04991d8651f8ab504e6336a36cc5d700c23c120edc77103b516867a3905704e641422a4c62b1192278225ac60d0ca510ee2eb8dc087d3191c3c080690c4e1884232847308de23745389195233207e46248a150db104d6326848b233204d42d685bb0b6e37642db85ad0c5e17c42dc8781121504d68ca864d04b6122c1f4840308760c549c985b916ce04d425a832b053e0ecc7228562896b168425a4135a32a04d42a485a196da1ddc59545498c9a10ec18a919504b6122c1f4840316ce04d425acb6d140e2cac9ec8859024d04d624791950c9a096c24584030fc210ec9c985b906560ecc09a81c105d622a415e89a28877193424585f5049904d632685b70c3a04d2160c5d50c5d05de70d8a0b0abe0b545cd8499176d0306157824080a3172c21d400780a2407c3b080070bb23ac4122824b207a3f6c8028bcf089a113c31886112051001e028901f1f96174c75880c1200a001c0bb8d1d10321e14162920f00020b0479780e50a26072c7ed8fe505062022160c051203e1d842b2903b046611b481482c1258e0cfc7f2860912da40c2160c051203e56ec4608fe50c1240c2119c63313224fd4a3680b282ef014480f8761089a1174227845b0c663cbc814903b218e02ca0abcbd32bad001e7e58eb101824014028901f0ba6037c0bb82c11a3a556496b8a9b10321e147ed8157064e001c0278849206e408c64985f51d8640c481e823309e6218c79785a10aca168c25a42c18182014480f8761089a116c319903b0e6a1e120bbcfcb0182014414e8297049a105c68385f504663cbc07480eb0582373c05080a718ee273c3c2817707150b067e585f504663cbc5ef80eb01d20a5c14e90052656))) (q (ReplayFast.packedGroup 6 0x7de03380b283db502c91192b083cb4cfc30e8290837f119c218415589d2001a025d3eb0f09012675081f71e4226dc0fb8f212026401c1e085cb009206fc12582491f763f4410a85e903ca11343ef845b089e1e8c808900b28de184413e897927fa4e04003900d1fc2163c33182548093008c803802b2026172c0fb8f211942002c7fa825707ae09cc40c881b1f760934907887f2aa22f7c0f68925058a3f8454d92d70baa3fa40258049009e297419381550ce2402428888630c0217d480885e50bc6195425885c51302402c3068a1327f227f43b684ae84af3fd480381f71e42113422d844f2022402c308897927d624920fbd01303ee3eec12b900708ba09ce12582451fea2f3c7e8425783ee026c7dd41f783ee404c2e682250112039412b800704e63f8453f827108aa2a4c45587d500c23f4443f8655049218043618ff484e7095c00381f7004a0224139844d152615a430e8655050623e2139c0671166095c00381f70bae09cc805803320120c1ca3e8d1508de30e480887e1276a386c20884df201d0c1e45980250112195432f865d0a7223e495882830bea0924155c75d281509ce517806084af039480981f70bae17341128025011209cc53f825720124ea4019865500c2402a139c08908be2a4c221843a84af008c80982171fa224dc32a89811a2a1fd439283cb17a1085e309800b28aa17d444b80810b8a32146f641f7a026173411280890016401c072851308ba2a6c7e88a7f008e0a0ca2a861303ed07b67dd83d11d4207b47e88bcf1fea06fc0f241ed9f76002c0f68f2104e23f84a2a82830c2600540fbc01b04924bf47fa8785058a17544028fe883db3eec68e80df103621fc40c920f0ba600d41e88bdf1fc207dc300894d28a21784804805b03da11d4236901120161824506900d08f238a420e840a83db008c5ef8fe1001602cc9fa821708f228348058611184a07b424192d10cbe0cec28f84b112f2128a10bc05b0d76102c0348ff5064e1b242388a1083ef3f8406f865503da402c0f9c499141907b6446846d184a00444c881d725a23e8a0f2cea1188a00d440c920f23f6228ca37955904fa2d3c24c80e51e4211b49c0900b141a3f820dfc417037e01a480381ed03ca404a0f6c1ed04963eea0f6d00700d23a840338fe101be556468e8fd11032208c90787ad0cb23c8423a846d2022402c3048a0d201a11e4714841c83cb0a840f281d7003d079601182a1132218cca1785cb1d4221bc40c920f00ce3f8480593f9141a14d423c801f0e5e398c5a6850b10d1007e011801e837f01a480381bf089e402a0dfc0230542113431986110c62468422e845b1e42404447a872107ee120c686419185ae0b0c16c8fb682d71ce438c4139860e254c83a4097902e2df2028c0511afe287a028c31d1441008e0f9802302d6014404b8c5f03ca07b409c8c3d279e32240df92431b1a25ca09cc051012e04e20b5c16b00463554028809718be2fac1688bfc82d7014401185db012e0e841d283e51902003c0b582650322311c9f0826f147d06469f0890e82d7025c02880230fa2176c6408d5518be0e840f281ed073e05ac0df81f7146e30dc66281910716328a0fbc0510bb6025c64087d103ee34f43eb87ab0b9a113401483a1074a0b446c88c4b031a4f8c1d58d452822360a0fbc051012e317c66582d11b2905ae23780508047008c04b95a300a1008e028859d004600f40b5865503ee30f45f88d170fc634420fbc16b0046014401e80410caa07dc2ce8c3719962fac3f1800683ef014401e802303ee0b442ce8c4b17fa36543f1800083ef00441b6416b80a200f492193c8812f025c4db8050812f16741d0876703ca07b43b1839f0556490c04b8d1f188e4f2432a8c7d03e630f42e6883911061f6469e826f18aa1e5c9f0838d02d61cd464d81be83e7026c0284097a4864f242ce8051045a175c04b8a1d0499025e15580e5004a167402680630f3e1ea43cd882500a2490c2eb8655032e07cc3b1824b03ee1f1c20d809708ca184421d920d001e51fc52683f914b60f2473440979a3e0394012859d012e35747218d6908a6196204bcd1f01ca00942ce8d1119b633e43f1806d08a6345c04b93e104e628fa0fbcd1f055601442ce876703ee10442488257042e24dc2e68cf3090233e2155c05105562f9492184110f8e30ac1d1839f1a3e2fe49e48655066e220c3ec845517e2092c52189ed180111562e6827113650cde2ce88390c0217343638bf104963002155cbe51a3e30445fc81f70ece12442ce8891182e095e02885d708ca3504a3f42179c5631f47218d6901ca353a0b5cc4b187a0b4c641405184ae085c0b5805117e22fac9f082e91861095e10b816b00a2326c5f88bfd27c20b4c61842198b962c6210bc16b00a20e8c1cf824b1802085c4f68219297a4f0210cc3a107461d8c1cf838b13da0e342f3887a842f0e8c1cf93e5278505ae028878f02d6095c2e08ab5192e086464182d3189505ae2ce82ab045a0e8c1cf816b042e037c22a86bb0666093210bc2ab286e01440b582170b3a08b41d2802c842f16742f4802b0caa228c49b85fd0122220c3ec8d3d1b1905ae48c859c80a305ac68f833700a2170455a8c970432320c1728c5480a30aac2ce8513042e039422e80511a210cde68f8c2b02d60aaca138c0517e22fe413794850fae) (q (ReplayFast.packedGroup 6 0x57e398800b0e3e1cbc346868f0ef61c340c18175094e038c27e8203173a27cc354890d17a212c498a8a132892565c161815f05964f94a5e81c482bf09fc0af8d08858726dca5981c482bf0e041e8954323de057c26582c3224909fe5f491f104fe0c5c57d84dd099245b2165c2cb23e246048b791790f6e4452165d18721460b2c89441758e62002c397868d0d1e105446d838f041652b4054812d27563c0c39d8175008215d23b5c5711231192e04d841c882b09f420a864a8e77003c4bd46f5850e539a001c0032771077600181dc8ce7000c43b44af8c461cac0cf81ab0e461f1c67684ae8cdb1bfc3d945dd8bd21772324ccb111ba0cca272d5e10c524ed2249c1030a6511268b4907705a6443221fc3951bfe10fc685902e887f0e546ff882a83a32524272890102aa40ca0d3c51b0dca5552094c43b082e1074058951d11e901fe32e86250542065c30885e311ba1c8c2e088170e6a0a7c14c86490c3a01fc41c940b025233d45aa838a825318441508449001e0054906886900d205b203fc5e30e6a184403f867319d212440f581291ddd01fe15081970c2218943918735102e178c3248299053e170403f81a7092612440f581e302521f543b1843f03a1192646e85c103ce432426186f50aaa01fa109cb6f14ae15b45ae40b18542065c03a821301621a3430f86178e3e226a215c66d0861084e03a80b101731e0436984210db6175415081970d1a23342ce40b1888601d64db865d0f020a840588075017211d41098069065e22d4914891e8173079c9fa80b908130cbc3e140b98dc21ab415e40b185321e04150824919f6084c4aa40758cba0a7c0a2878105421dac3ab80b100ea005c4aa86290c4e02e460d851e817300341508197071a3a940d7800920a901d605880750ed6263415080691c4e1d5c14c829f028a1e0415095e10cba0a840cb86290c4e02ac05188e101ba008405c851f035203d205cc2a1032e0e340d7840920a902c6150829f028a02c203ac2a1053e051403a80b1816618a41ca864880eb1dac4c682a100d2389c14c865d053e05143c086bb032e19540448075089a11d423686290c4e1f842458201017227946428573071a1eac0588da3164618044409599061102c656e8b0f153e1cec59440758ed6263415080691c4e01d430b852c80eb0a8432e8075016200e4713898d065e01a43ab829927020a7c0a28781032e062c2d8862519e210ac67a8c8b184a159424587ab123d1dae14c93810cba0a7c0a282a108621a9c354846b1c221dac03a80b100721d6c1c6851e8ed71dac12642ed85da147a446c611111a11b465a49398baa1c9431183cb0b8924dea5c842f1ba524d6397863292631cc4799492d9d3a021a494c6330bfe3852493c1470ec1249602490911d69248e604843092334cfc152404f88f6013a1d1c3a30831243e14b8adc921731ac240404fa8d6013c6a948bf832e0a9432588be91f30a2c15248f19ff200cc7fd4241a2b200cc8a940c18482030481680068a6f41c4839853720ed23661b182a4811b044c0b4808d2641193e653864f000e0b44000464f85a6253a147ccb10f8e17bc147864b056634622c9cbf305d23f7c1388f1e86c7193c1b14549a4ca001c2c98eac84830304120800709a640aa011c0230a91233e01188d88e23008c38841b1804606c2455c02313f5226e011890a884b008c212431380460c4a3fdc0230ff501f6011807c8c73008c31c425f8046097a27ec02309f91426011850883eb008c0fa43ad80460eb2324c0230c9102ee01180ba82ff008c0bf48918046381a073c02301cd21ee0118fdc90d7008c8884869804634ea176c02305d90576011815c90c7008c7b5485d804624d21a4c0230691140e011850290ab008c54046458046191241cc0232105205e0118cb686cb008c1b2429380460a4a041c023010520160118a388fbf008c6dc47d58046376a3e3c0231ed11eae0118e24863f008c18f47a3804642523cbc02310b91e3e0118fc88eeb008c43540c78046031a2a6c0230a991db6011889a8ecf008c7b04763804633623b0c0231d911cf60118f5e8e73008c6fb4719804633f2363c02313011a860118e468d03008c7334663804638fa32cc0231c9d18160118d008bff008c73145e78046233a2f1c023175d170601189e08b3b008c6ec458f8046215228ec0231991102601184088a23008c6e444eb804633aa0a6c0230299137e0118ba6895f008c66044a780462fb2251c02316f5127601189648903008c4b3447f80462a52238c02315d5119e01188f08887008c28e406b804601aa004c02300110f2e01183ca8863008c253442f80461272211c02308fd1086011842e87d7008c21143dd804610821ebc02307d50e6601183988677008c19d429b80460a6a12ec02304b9091e01182468453008c11441fb804607ea0f3c02303cd03d601180f481c7008c07140c5804603121e0c02318b10eae4d08a9f011a294a1d2c02307b90e8e20d8c8082ab13ac0aa43a185be001a1cfc37b023601221b6c90d0f2d0cde4d08b5f161e2d6c1b58ad0863b008c9a280dd07d504363ab810c860f2c548ea42b1850e2c0a148c7c104d5081614e832b15ea283c1988b89170e0a4410289b085231dd4350812f29462df2139c0231d5e0eb461f425780220ac470141058046041212ace6b2201) (ReplayFast.packedGroup 6 0x1ccc55b40c99c36148c9ac403d807a06fa042c637036100de0428f1f006e1bd2042ce9f2006039401b8ff71512175c0428fb9049a17340878d511ff204ec7fd845308ae03247ef82990cba197c84592fc827717d42eb86110bba185c604940a821f00dc7fb86550192114c0308ffa819302147dc85cd049a00dc7fb85d708ae3f7c033947d0de64bf468a82a500c211bc1c28599042e23c2042c03701363fda01bce9f2006172c04280c9006e3c7c072813a806f400c2e58e9f019221bc40c920f23f602142ec80370076043c446813b1fbe07cc7fd413b848a4b3c7e740c9810a11742e98f1e810b00dc32a8fb9010a3c7c064844d089e116c3198ffb20021cd40eb804a8193032414b80370caa400c7dc80851e3e179468e881923f6043c7ef826f1fea0f44498856502b503267ad8fb9010a00dc80185cb1d3e3c7c2f28d1d29323fe432a881923f6043c7ef826f1fea055402d856507a2502c06482a50276056e3278445046504ee1dc93ef0c0a1b4438040c9843e021478f900301d203ac14e813b07160e540bf8731184a03220aacfb91a3a20648fd90031d3e3f3caac815b28dd043e74f938117be09f4a378fce810b3a7c80180370caa117403685132aa23f7c7e7827528aa3fd40428189019303247fd4037806e3f7c0878f1f07a22f7c0b68155089a113c22d81f70c663fec2d3900082ab043c78f80371fbe2f7c7e79049200500de0878f1f07a212947dc80370bfa09bc7fa85652002116c80189031032207c40d886d10fe210430086bb27de001c0aa80c90c9e1a147fd844511ea309423c8535094214942bb45fd894a043c78f85e59f725544226844f08b63fec80086110aca25e43c244a5894a3a7a2e9c03b0ba512960878f1f007612942e9c44f1ff6176444644a5a00600ac45182451f9d043e252900280db01b42e98271021d129674f85cb01ca12922e8c72501c51116800920f1fee11b47fd93f90c1214d44b68ffc87a7197c03f40c9844a19843c2864f088a039478f80c90e863f7a064c0e51e3e159480086cb083e001c039860b0a763fe44db80c91fee226424783d3087a206424c920f1ab61e343048fcf1ffe38a47fe453b90a611ec41a88288193182c039856520021b2c00385d1136e3fdc44c83d3087a2b7440c881b0932483c43f8d5b0bfa18049fc85e50d7e14ec0644445844a198420f80070ba21e1432786cb088a11e424788091fbe01cc3058457087a3c7c37ac9b71fed111611286610052013c7fc80070ba21e1432786cb0e263c7c0e58fdf067e111437a801b06760afc395865f1c311c4e11287850c9e1c4c3a1c33f2b751c4e11287850aca40043308fdf136e3fdc44c83d32ab220647e7920f2bae4ac4304841d09fe3ff2365c45108a640042b28f1e8d531a24003466998c24dda018c031005600dc74246618cc20b0c7f646619d722bdc74c411b8232046c4e6461788ca175c030818b0861177614c80608b934cf411f875c8ae748c420785f10ea915ae2e4928c837706ec0dc8a028acf18fc08b454f8a22057c18a863f173a045a28ec09b028905d60ba8c268a230c545ce83248277144409d8dd489fb237c30f86250b72185c71c44dd884218d20ecc8dd07b905ae3b881d9113a05ac36588b10e8a22220ecc771110e22bc0ec44cb89864cf491444c98c56188c485441989261e0c63c43f3a20a3ec413890a887b7178c08143d98406128c539824c878b15ac12643a38832176c1d143a18eae1aac43442b187d61d8c28082b0821b0a840cb838d021a333a165c2cb12f90c7e18f876307d61ed4280854e8597159c4e242c385ba0e82158c57301c50a4e2e783da81df1bd419d801b01de1ce213fc7eb0ffe4d8c14042659612298210ac21504b319c464842158e6219c4369877b065e0af4389801b052501160918044838314143b3415d849a0a6453940ef850a0992061c51b171d028e2ee83d8813b1cbc392871f0e6217540ba80e3086252b405181c5013a19c441d84150f7e4a14152409d82be05d4398872f014607148f480ef02ba030c04e415d8e62002c2ea871f0e4a19bc299929510aa575445540c382be1c7c3928175052e17540718431295a4bb40ae409d8e3e1c940ba80e30e62175421882b10e5e028c0e280ef02be4f948f480c3054a08341df809d0a2a4e4c6cb8aa081df1cbc39880a323ce071438f872502ea038c21885d5295a373c07784150ce2030a077c2a5041a0efc07a938900d1030e38f872502ea038c39885d508620ac49bf872f014607149f291e723d2057c145865125fe0a5419989ed1b8a1c3a051c71f0e4a05d407184310baa52b4398872f02be1c340c1846d015211cc05180ab1e464c5407781c1018601a45ce8e0313da47c43a141c18ce220ec20a81c1054a08341df832b2a7903be38f872502ea038c21885d5295a11b4a2480a90e621cbc33793bb082a0704152820d1d35030e38f872502ea038c21885d5295a028c79193150152030c5ce88f92b3a4ed2061d3eb02be1c7c392817501c610c42ea94ad01463c8c055847301521084236844d0e62002c1248e87066608349da84790b4a1984aaa853309da2a844d18669033a049428e80ef078a030c7008d43219600ac68e8215044e206441288730f120fcc12c90fa82eb19ac2ea869702bf1a3c38f87310016057c30f88dd0861))))) (q (q (q (ReplayFast.packedGroup 6 0xc4402085d71a2a4e14a5c832907660eec7818122865306b45714321833252cc03443118e960666150863301760a84799819885b70a7c41f425f84be0a7c0fb80bf107d097e041825f1bf10b3e0a7856a84bf1cd4005872104be189430f892284bf02fc0fb87350e5e097c081883e84bf1cbc31f41418cba34ba05fc2db04be18ac311873500161ca40a08ced01061cbc29680bf13960b3c14a89a6859f097c39a800b028233b4234862903ee1ca439082a5252207840f183112286218a12fc62b0c461c8439a800b0e520504658857b0c5207dc39786cd267a48c4a9f88f9046e0acc45c841910cd06ce20b81b3281505062c0846f08d215ec314862b0c4607dc04187350e521c84397825f252207840f182db052a106450381a7001602fc9da87e1091a1d7ca0582cf002e050445e84c10b7e229c19042cf90d214544b68123059d0b6e39a86290c56188c0fb800b0e521cbc59a810284bf18ac31180830e6a002c3978e3913d907de01185910e5e1b9404187350dc60c92011c2a100461cd437180830e5e1b948d081f7170252b20fbd1a10e6a002c1ee89ed19da1ac40b7832880471cd4150800b0e521c8439781f70c4618ac2378e39082e14bc1e58023052e22e20fbc2a10106153c39a800b0e521614a1781f7136e175c030957d1d3a156442e825e83ef1cd404186e30e5e105c0fb8e9d05b6159c29742db8542020c2a7850513a60f7414b85ec83ef1cd4041854f0b65072e2978411039622e20d2c123079e00da041c2db0e6a002c394872f0106188c3158b35034a07dc08142e794c61c3c1ba819483ef069439787290106188c39a800b0c562cd42c0846f05b61c8420e84170a5e0ff41fb85c1096a048c0e5c27d0c12243a0d2c72f0e52020c3118735001618ac59a80858a66555401d4083810a1cbc041818d834e00ea042c72f01061b9401d82db13221cd400587290e4204fc303841d08364684302842703ee2152041c7290e5e31e40c6873500160b9c041852f034a029404f8084834b1cd400582db13220b9c0c680830a5e181414b958312660f74a628446810706341738067262a082c2bf8b9d0a8e1cd4394872f11d2385431f95db03961e3c041825b034a3e247bc8f811eb209bc8f78f3709b6174a0d2c9b7034a34e420b42e785b61cd439487210e5e04fc31f813f11d2169a0c6c72f0a8e177439a82e70319177639a85b38e5e48848e7804a85cf3e241738f788a8f1ca439785b32bb614cc397873505b61ca42d995db0bba151c00589910c0a17f413e890f0246022474e860900c255f442e46098bd61bea302c16f07ee54922fec5dd0e5e1cd416d87290b66576c2a380892b060f7428085051d3a27442f2c061082d177639787290b66576c04482db0e6a17741058c79052e24cca629255082e560c28283dc8bbb0b6c39a872f092516ce397852f0c7e23a416d87350e521c8439785a793222de49f38bb5142612e22c8c7290e5e31e22a3c13f0859024675589af0122296a0e0c1c1082d107e314859085b70b6c30f86250e6a002c3908431155213f429742db8076187c312873500161c842188aa909fa181a16cd3930075080e78093b483970b6c39788e907ba1aac3bd87210406072c105857f01060b6216dc72f0e6a0a84474877b0e42080c033854f0b0a4b4416c86110c6217646de42d984b60d9a0e5c9c9031b048c01b41898246272454c803682770c5410b8b9680df0b6c16c8006809f0ee44fe403b9dd6458c01d90b900de3e0c072804f0b4e107420d818921ce04ec7059557048a41d209dc21f0275062610f813b131217d42d98bd10c26016c10f82450506515445988971b56502c04091d90ae6310c91892030fc20784318855718ae06243b28e22809f01bc7c180e5004a00ec85c824520ea17340c690e70dd21bcc0339155130e013c6d5914f1012337a0c6cf8301ca01b40e58271228e382c4c382a100c101be01d90b90b6609145ef907521ce01bc6a69147031a44e41378fbd089a383c22d8611111a30948b086350c6200342a3877d0cba27bc0ae418d807642e42d9824520ea17340378d4d228e00a45ef90e7043e15948b0845b188a2064411881b104a483c3d2887f2836453c76195d708f228348aa861108da120c31a8aa90bc501be4db841c807700ec20f806f031a17744db91471c1e228c6228499103247ec907946f141a09f49c090e6831b00ac0c645dd807601bc20f85b30bba11349df8e0e8bbb0134031806f0f4a208c622818d936e451a037cc670076107c02685b31f06382c01280e500de018c3cf87a50f52208c04a891d228e010c0c68c7f22c106360c685d3a7ce00da01dc22d049a455402685b300763e0c01280e500c61e94411891d11fa451a01dc03b1119169e3259075049a107420d8a8922c6037c033813b21ce26dc7c18e0b2aad15de36a8eb88a6b135c10b8b228a4b1ddc3b98bc28a4703ec9c444a580c255f4245411181be0d9c194803712e20444252818d0126455c8a880331dd912967bf8f7d009e3a2a250c30304990bb6176878488af0ef43c3444588224b6217dc01f04990b2e3638725048e24e2119cd6b12560bea10bc2df105907de126829703e74ac428581ec837f18cc49a8735027d06c63ab93f2805f00bc6ae417f98ea2aa450a415b8f1e09746b9415592ee02d407282ca821f) (q (ReplayFast.packedGroup 6 0xf063ef83c0869316c442641df83be0d221d6c1e10a050e0616482e11f6d0d960038001058e193a1aec66b085508ce1b282a1032e1754a1a8635075a33fa117c501086105261d9814192a2085c2428f4881170504045865f0bae1954117814909fa18d4720860f241a109c006815c82930504045865f0bae052436980b909b905260a0808b0496052432f865d0bae52cc90680110812147a0a0c1490116197c2eb82990466092ca59920d001e1fa41ae81410c6a229443c851e82830a642eb920d001e1fa4a59824b053e1954117865f0cba187c1ee83810b72050419943dd845e15421c0c0111f450dfe1bf87e31e710d7604583298bae197c32e82470d2d08ce213808b0cbe197411982470d2a384438f8133049908ce0a494b30f09061632e84310bee062a0b2d1650a8d052604581650bae520432a822f02a234b4218920d084e00440a4824c82cb022c14f8655045e4b640a885d71a5a10c41e9865f0cba187c39a87310b822374a59920d00221d8c0b2844501822df20b2c427049a524c84b841a82a3175c69684310cbe197414f829902a2205c89341518be6175c6969481241a00341218305199d05262cf85468117175c1f185d7258205240cb85d700c2264404582f90929022e045856902920544319942f0bae52b439885e302ca26bc4c886b9030a065c0c5806108360ca401d854f2bd60d74152809b148e00b411e830526a608ca1aed24b15bd0ca61028328811705440c280610bae50bc4c886330292065c1ae809d14c257ac045849505f20e021aecb71027d06162eb94ad285e18cc0a881490ad21cbc1ee83e3037e059637286ab040a0ca420d41518292065c2eb8061088a264470641498bae2644a5686310c1e05240a8801f09461a5a0a8c14929664cac4db8e9d2b6629842eb86310c1e0184a5681f7022311144db825b052e0a743a4920d084e0444006877b07b105262eb8061295a096c9958297053a15a40b2835d03ee52cca81874906ce0e5c191803b006e49d40a481511dd23bb45bb8b8715aa11f4aa9825110262c5c0ee9315030a29821aed32b00c2175ca56825b053a007c10a809d0e6247fc4278a6106ba01242aac749022a025a00ec01d0036003c468892c8aa31bfc658889e85af0b7416b80488a9b53140cc4525875e4a1c29245118aa615440f49366890f091c672448585923cd2224c68f189d0e262888122861f1d5c6568797061d00c60188d351d7a009479d41af8ef62434071413b88ee02fc2c341298246057c3fb407f8276112202bc56508da514c2e388ef00ae197c03f812908c611b402b865f00fe04a403dc0b10a65015e477807b082e11b4308863100f6468431985c711ea30942b2848509060fdc2f1848727ea02cc0d788ff0d020e2402b959c890f1c8c395856500ce03ac6e583c116aa22ea03dc8ef0b8e514c2b2807b08c707445ae407b88da18cc3918991285e23d461285650b2215c4243807b03d207841d2855480f723d4243872b184a11b403d8681016603ac2a684630a5915c63b58571071202ca2c8c8f508da301c90284830d02178ca758ca887a7184431a83d30c6115be0a580368817102c295840e8ad720fc5bf95e087431a841e442618ef63b0c1d082612bb5159e5638ab8808f011c6ea44f9a0a2168413782751ec90a1689f82e920d503d624588f701f6388a03cc00b254201e40ce81a911f6008456d828501e9136e314920c888f298c08a8a18883301244cd82dd058e41721d8c12305d50c8699f82a5064218ac198824b0d2e0c840f28731013a1cbc337867102460ec429486070a5e268a1d8c06108da01a429988e286431cc404e872f0c46065c48c929103c2078c248848d0c9a31ac030846d1096048c20b84630a5e4e4c0458a56847b0a7414a823d0bde12d211ec2950492091411e83210bae3f149da436d848e01aa190d3b5052a08f4a058249173a087c3bf8321070a1cd439185e3076e04cc539800d0e7a0db41d886230b8a179442643b18c62264442386b90a02230a1b6c5e30e461cd427c836d0d4e4ad2190c295047a502c124877f06421cbc05f81bf19f6003490384168643087c19083b10c4624341358b348763087ca17856f075a2bca190c103048e01ac24a423d849208fc11e83210c461252190c4b5043e215c29f83210e46040c9da4321843e1dfc0718cb1060a175c2b9841727690c4636d937684d71c7c2e841998762066420c83210cba106c188875704d50c8603485d72972073420d8311894614ba135c19900d20c8422183b10622038402085d70876065c09193c5299a1e5465584470c42197432f8b7f04d6136c1d981ab07ae0e3418e828920a9136e781820d09b509ae32f865d28aa415413544db97c22e1455882d5021e477c07280b4888f34540e684470a8e479a223cd151c321c641de88be88330664034832107620c4402085d7032e10643108aa91e15106603484430082175c21d81971a2a290473d845709b61c621d8c19900d20c8418880410bae10ec0cb84110886106460183fd088e2c843558d151c3229041d84447888e197c22b444780d2110c02085d7032e111c310842109b71adc26d45478766333a26dd49b0205111e31785c50cba097481f44198832066403483210cbe175c02084110c420a7c1248197088653340928d0501ee2f6a20cc19900d2) (ReplayFast.packedGroup 6 0x3a7428c835729da0722079c7230e560064311862b00f20a8435b9231267a52d42f1852107160d04147402780f2008c297800b004e05bc0f980f30822048c2d184a883e7002c2978079039228220b7c16f004e002c03c80230a5e0064311862b00ce48c499e81c901e610441fe84d70b8a3e7c72f81230092091414241c9803217ac0f9896c82df009c03c801900ce05bc2f5867727d20f7c8fa84b882df01e4011852f004e002c00c862b00ce03cc20883fd09ae2324487827d281605bc053885082df037c74e83551756397c36e86c481e70064311862b082e2d2c2399546804f01e4011852f0032188c315800b155213cc03382a104d6048c34b81890cde19c49388263246201244f6913b227a3b9489b910921c6009c26a80f30436243c13e825311720f0c899401980320a840b7841d082e175436385ff295a10bc66a416f803201e403382a10c6650bc4c881c909ba008c04e8731136e3a74151842704c904467c7845322f5025e29586e480330a840e480790c66008c4c880192342106c318816f083a184414b89b7241a109c74e8011049a493426281ec80330a840e4863300f2008c4c883690ef623a4aed898d003216bc308816f19720dec1e383b50222025a1dac2a10c661dec45e83b4822301e401182a10b46022c0888b08878f0a843198991039200642d7816f00f20da44c680230ef6576c3088cb90a9e025c26b89b72966331a1bdc2a10c6626440e480190b5e05bc03c8369131a008c3bd95db0c2232e49f384270b46025e1508096803301e4150863303920da44c688e9285e242c2ec85d7082e1dec1bd8019076b0a5c1ec437b80f2341c205436980f20a8414e89910a5e18141bd9503012e1d2419181190d3a00dc34394b306d2190a1bdc079054218cc14e8991004614bc30286c9011617ac26b809686d303a407588ed15ce031203cc079003d0bfe1bd804883e70a842eb89b700c211bc74e8c5680f31104398800b0e5e027403382a100f250bc1da899103ae096c0f9824b136e3a74151826586d225dc1b341f388821cc4150807903ae1cbc1da825b053a17fc4c885d50c6250bc0f986db00ce085438f8351013a1c9420b847d17ee2454aa080492a861554530407983e61b6c220873100160854150862304ca105c165852f11720a7403c42658baa1104398800b0db6188c20893130ad2071c14e82fe83e71104398800b042a1c7c39285d500ce0a8420d841d079601840f9862308e60f7c1e481c7053a00741e3833283e7107412582a100c2106c220872f0e620ed412d8731053a0a842ff871d0e5e0ed414b81f30e3e129c033821506a202748ff83332a821cb402494eb0a060992220c2a1020910de30383d7895200ea1d1c4a905090e260058f0e8703181c01d4365801a21421a9c5d510ae18ba15ac77b02be3f5a12ac2550a950a6e041873683df488c5d9850b1a5e07bc74088c115c9087e1db82a481ab035432741e5889a02cc68141018042105a06ac36505be0e02010c1970bae01848ca848f091a122c2528eb301aa1d7c3a88101297211341ef891b032e36740108d31091a078c0f581e5056a08a437086070a5e00ec1c4809b0586350a080c21f0bae0404abe421f80d223a408141b780de16320d4c5d90e3106764b5896f12b2257c0ed895a82c326dc20b413d8b6e1102092ce9d2a8e016c10f80d104aa16f415a8c4300364b341598dad086d030e0ba815f09e900f60618331018606a401c83d702c2057c39380e9007a4f1409289db027a067406d924b07464ed20cec1a900720f5c074813d0549058600f803d018600e49e2812513b606d49f5832f027a53340ce8315040205845378e2d18e6554c57d8ba3101e1fe471394f306a62c7a0b0c03d00724f140db89b70999030e06180392789030e01c94cd007a06d40db81610f2a0ccc9f580c30536002c0ba83c784923a1a0b0c03d007253343ca81610c0e06d49f5829b013a29ba14dc69514dd05860da81a900720f5c9f5800b036e17ec41781750d2a03a414a831d07ee5554537413d807a00e409e93c50bf6488c35583c6827b04f431481b5053e0a8401e80b10e96181c34a8b632b26462a09ec2a11b6100f601e852f0db6007c3a5852c80f31e4c199403d807a04f460d403d80724f140ce8467007206a414d81b5001601e40b08533299a396414a831d082e00f42944079833a119c03c8533082201a203cc3310072067423394cd036a06a40048079018a3964295845508c202c415244619ece0a649da44558512165a120cf8904823bc2168c209134901d636d80750caa0cbc48b800106621aec11282d1000e349495e81870b3e2084230860111061f6422a8d9321f24414ae48ed688c3061c8d691c710221184437459f844a1f5c44089b30c02364c3e9402f9f261d1c8618efd210e00bc8c845918d122a7a2b8cde51dbe378432b444992123cca1d0c77b0891085e10b8bd4825304a4996422184420e821b6c72506d912b6197863e883f092c20f406f80de12b21eec5bb07b90d262e18348897b1abc25e41f397ee07ca12bc01b04ad15a62ed948283bf07ac0ef43ad83e20eb200cc0170031154e2d887bc8aa330e458d408f8306023a2a3ce610dbd140e08586d689bb0a8436c43c387861fca242ca8d0aa511f62de8644885700943f143e38c5622421eec5ad202d))) (q (ReplayFast.packedGroup 6 0x50bcabe849528fa062c25281ad077a0cc41958766822b031c03484110a36021c00f811502021c3c70d852f062a0cbc1988a190402065408c836f0d9e0ea208ad4a7010f031c034801f00c2175c0cb8115010e06642088529271e0ccc50c84950e1e386c08c83df039e1a542788425013a3c2c17f8a62839f007c1d98492833304540638069003e175c0cb81cf02de125470d846f07be03040cc85fb0c462aa20e7c01f018e0454911808700d2175c0cb8695265a1a5c0e3849d29760ccc14a9530810f04540638069003e01842eb81970a56276c0e786ab12221acc1fb866303d207840f88e1b08de0f7c23983130e7607ec04380c10442345208ac0c700d2007c03085d70c0608141988203020a19bc0af87310229080e0638069040a14ac00f86ab0cc60f7c237816f1bce386c50586890405081606380690c06007c2b4816f26b2386c343800702322862101c0c700d2180c003801f049601842eb81970836300c4b687b109c22e7a0b7c3f7020104560cb82f914320b9c5318e1b022a0122063c2030492081400f82a5019e031a078c633013a02ca067d3b5107e11b424740c78496007c10282a504fa031c082809d0e621cbc1b880cf02de11da063c24b018e0d6400f8205062a4ed441f8aa1089a080c12482a5035a567413e848f049e0cfc02b80310402269459583a9101a1f9c13c827701ca3b7468e8769102231342f4823101e20862101c01f276a08140308f00818f081400f80c700c2080a063c01f018e4ed2085c03d10c1031e00f80c7065e124c063832f003e08140d682a5050e092c124810b05fa56741a580e308ae0acc309848f032e20fc14292cb0c56529414785c482170cbc432852d272629ba063c01f040a06b4124959d054a123c00f8205054a0a1c0859229018e137c142c83f08d208562668b5c8217007c10282a504960a1c18a88eb0a3e1c14236846902162ac4142851b0666281c10a959316562dbc16a91df0ee6039432d428589c62d72102c3310a660ecc125832b052208141428e190ac508161dd8295076608141258d4d06560cc40828e4518be0bac3fa880485230cc4aaa420586560cc412583b3040a0a1470c95550ac5081619882050766092c195801f020a391404e829102df05bc272429188ee22a44309519140e54ac4d14205803e18cc1028285013a1cbc0eb81e4842b188c0cb80c3035e1bfc148401f8032007c17981050e62027414e8067042a1b1c1a8954101ce0bea179c01f1d3a006414e82f30e62027410a92932a82048c17dca071d4e0122179c105003d0b6e2f48218851f16e411f83dc819f02cc21680ce850b0a1414e82da850b1dfc19583310c560ecc12585332aaa158c3e585b9024616041c4427f80d252cc314819884cb0eec10842638bae4afa053c0a71a0909866ce879c841f083c2a487cd04e203948818d5121f9094e229845f21fe09c484c421b8ac22f8a0ffc1ff1a5507ce38f83a081870e1c0af877b01864ed441f85810cda0a94ace8651267e08ec11c824904c1030e3148197060e191c0f980f30162189430f80c323ce120440e852c83e70c1c323819703b3189430f81d883b7048c465803683970d0c1c641c98f861db428f41a9a80601a20b7c1970642120c16541498ae6502a09dc7310c6a18343988d870cd103ce312861f11ba178a05dc14923bd029e0af8442814316bc2de86111d6501e62268a588067114c0194069803201a2013c45d06bd008e5348a48803b0a2ca054019853a006400e82a10046374c07989b7082e02840538cd7270a01e401380bb05f6341c14b80e901d61e8205dc01901e6029c99440278032007415080231ba603cc4db80a7004e01e499480a90722549c05d843f07460122079c027003a0a840118dd31c32006403c9547053a0a5c09d80f3083a105c23b86110bda14bc3c3862f0a0a17640718fc51ba20c3c66940f382760064013801d0542008c6e98e1900f2019c2eb81cd01360f7c14e80f31ba104ee00c829d1d3a009c00e82a100ce04ec2eb83df039a03cc710413b80320a5c14e9547004e007415080231ba601e420e841708ee17b429785eb0f0e0fdc28293a50352038c2ba8fc5001e32b46a44027803a0a840118dd3270a0064226807900ce156c234846f08ea107420b9547053a0a5c29785eb0f0e0fdc28281a9096a1c6417d8fc501c608b43b782a7004e15f49318cad064a04943858f410ace3822092ccbf0d3d009e37582a1027629f43849527004e149497d880b177e2b8413f8b24804f2d245668a97168a076c5854023803a006403c829d004623a404b80270bb2175c17d93b325da1f3c4248b75072a2ee2013c0790046263414e801d0032019c013841708de0f7c9948d4901e70e5466794cd1b1d009e150801d19ae386431786111e0a01e401186e5012e4e1420592b106c9008e1508f33003b006403c82a10c56188c00e877b1512243471c890b0d8e09ac1e585ef082e0f7c428401d80460a7400e402380f2008c00c82a1013a4bb46c782f3052e2a249f384af05f5007600c86230c5601e40338027083a106c544846508e60f7caa3801d01e6181c01d89ed154e049495840f387be12f46fa402780f214bc01380f3003227b40b78a8907c505be01387230e6201e4011852f0032188c03382a10ebe0e2c09181cb082e119423992c72a8e) (q (ReplayFast.packedGroup 6 0xbc03482990492197432f829f049619546308ce5030e021c19980b12b26023c04887e900361f0c04c91de8123564c04880b90956037622e8b4e81730d3c9af80998612009c1a64091813219e48ef4087803e0a7c017806901020cbc043851b01ba1954124824b18c233940c382ef2b26023c05c809108ba3e443ed8f5081bb2d4c5078b271bbe2d4205cd1730fb642ea048c01f05424fd414c9381021619541258249005e02046308ce500d20a7cac9808f065e0bbc0c3865d0cbe113c04887db162642f48b2833b1f5248ea048c02f00d2007c14f80812b2631846728b632321023e7798ebb1dfa3bec7668d5b08ba0ba4746810b0091021e19782ef005e007c125808118c233940c3806904920a7c32a95932aaa42fc77b87db2311020602e801f005e01a432e865f053e0a840cb80c30c3e189404e8fd70122041419986f90e4207bc25f821480bb007c02e8629054200bc034842d049602cc312861f0cba0a7c0cb8371010e048c04c405d8246017203ec4f909f6228c6d4405d849600bc03e808f0062007c14c861d00ba01a4124829f0caa110c040813a811f007c150846d01650206a93904d06f101f600f829f1bfe007c150802f00ba197432f804900fa02c4275824b005e01a402e8213232d01f60f2847714c2044c507405d803e00bc03482990cba197c14f82a1042201f4047805d0c2622cc3f482670886161c5ae8081026e149c1d2894a811f11a42c5407d803e0a7c6ff405d849600bc00f82a11f3600c403482490caa110c09d402f805e045400f82a10cba197c047807d1166110c02e824b0a9a0a7c10882ec805f023c221801f022a153421d807d05420174af582990492197432f829f0496065c32a80b90022006c00b81a9240e00bc1f4821101ba0bb2017c0170022065c0178db7020e147a017cdff005e02640aa85668173023c221801f05420174af5824b022a15348e5807d0492197432f829f0caa37fc28f802f009210240b28566811f092400f86290542065c08a808f082219740a1819500fa092c05c865f002252cc0e4408f8172023c00f861f032a003c5b285d70542065c124865f022a19743d1807d00ba57ac12586071b2d02e600f861f00fa04542eb82490cba197c1508197017207642ce84110aa1023e00f824b053e197c32e85d700ba045403e861f0542065c12487a30c5252cc0ca8011001e2d9451b8763011657ac561852f08360bac55b87750e4242047d3808f124901f60b8801f0cbe1cd432e85d70c3e0a840cb8249022a1e8c0ca80110ec603cc02e807d030a0f9c29780c1156d01f600f82a100ba04542eb82990492197432f819702e6184c3f4826719ba05fc658826500f906562eb84db003d05ce0c2805d07ce05ca0c2c115003e26a413f4173803e017414f81731456500a0b9c01f05420174af5824b022a175c32e865f032e00441ef808b07a605c440b87350f86094c0b98451172105ce7928fa505d23cfa0b8c01f00ba244a09dc02f009204ec0b2c0b509f213ec174837e8277551451b4115803e4b6431085d707ca003c5b28629279e0a8402e95eb053e092c1098aa1072a25da086d2fb1655029e7448ed104e23ada02ec01f00ba04346a685d725b24f3c1f886290c4229940e280a70492007c14f8105071a330c19940a7803e197c1508197014d043600f805d1a9a175c14f82a107e24f3c0e2820106b2024421d838d258e04265958b6916ba14345b74091803e0a84061853280bb175c124801f0cba197c12582a1032e195402e86290c3e02743d1874b0352022c007801116ca1d8c50085f9012210440c288dd0a5d024696081971c6a472c19c813b021a042434580910229043674880910d823a52084d2a9021a042421582e91e51042608484531ea504ee42d8f091d5602449ca81fd0fa63d542e689d4821b2eec1748f2d08a6409a084d04505d23f5202ec05d003e11bca1a85d70542065c0c594810cbe19742388c6104c6153421d824b0212106c188880709461ae48b281650a3d042602e801f08de50d42eb82a1032e062c32f865d08e210ec0d494750022142c3b1405d803e0a843a5801f0a9a10ec2eb82990cba197c14f82a1032e19540e287a70a720424a1a8c61011631bc31a818b0276059421092d500ba10440b887670a8e04320b8c2a10a1603047a2405d94ca1e9c124824b083601741ec86b90a020d9c7a2855d041d042600f854d0876175c31083df021104568238ec1214a1f8c8534109803e0a7c0e28a650f4e0a64124865d0cbe0a840cb838d02e64b1c0ad81050eae33741a18c8520aa05c40848400820b007c32e865f053e0a840cb86490861031e39d831c810f071c135401f818e01a400f824b00c2175c0cb8087022a1d2c0ca846f07be066470c8d15039a52e4082854d27e632e40608e1b156e123c1308b75123625da0ccc195022a031c034801f0bae065c3118199066238d40f982a48333065400f80c70e960454043824b032e06643878e1b26b21a1c30382490836073c7d790d7214e4714789802501ca013413a806323161e6c48d91fb055d073e36389390e621fd46cb41ad864200820ccc0c700d2007c030848f054a031c03481950c46175c00f819700c246542e28d9d07be11bc3a58115010e092c30383b30776040c35e87f50761065604380c700d2007c2eb81971322) (ReplayFast.packedGroup 6 0xaf43e187811c3102f600c8102817311d40fb932a816f17cc2f140b18d8e175449b40a7a702267a051c731088500a600f80290cc10266aeb824c8053007c01485230aed00a62918ec68027007c4db94b3002600a49038e75014e026404580a308a616ac78340298026022c4db801f084e00a422f80999d2e3a1416f8e8a805326dc2eb920d0026029c05b4013884e26dc22294b30026022c014809923963d1c79e8f191e9224141674099936e022c00980292966114c04c80a38bae007c1e987848053007c79b845f08a641dc83880830875004e01494b3088a26dc112808b003e093400980a30bae483400682250162098c31994350c1a0a6432f824313fa20f2058c01f0586020a009c01f0bae4834007824d28aa004c1e9843b00c2241c14f84f909fa39e40c44029a966022c222801f25b2006401486550042006432a84948053173401480b1058600dc1749152816351449d4887d092e20da053c5d7241a004400980a701623184a1a928f031608ba058c0a70bae483400980110efa187c32e887b0ec61bf42e040a7a5b200642eb920d00260044319942f132255f494782b10a561cac24940a3814640e417491c68147028c22c8f2d05d23eca051d1b505d2409a04cd09d05c23f02048c03b006e133c273915e811f0464354408d8fee1122043d0630592429a040c1f50c0d01f62de843505f101d618084cd01fa074201ec081163e01d45d28087007a057c5d4803f167626ec104835b250e202c3ff9361095a2bea03ac03d0ef6021c0af8081163e26ec01f8b3b04122ea415a8359250e12b400f880f15f6576c3fc831729e62e8a01ec081007e0d840438b1f143e01d403e81b5007a306c07d80f70dee0ab457d407d807e2cec4dd8081163e2eb4378820900fa02342ad8377156d023650f803f16760c8c0408bad010e2c7c4dd8ba9071a2adc8f4958d16ba2b7424c8b9509764b2c4018bc92b3901d601f8b3b1376020458f8bad06c2021c5d4838d0fba203444a880b0ffe1bc41048049194a3c541748ba500ea1de42be81c5156e02246ab408794ce2ea401f8081163e397c0438b3b102a204c3e28167137608240c98113143d021e30d8ab6810300fc152803f167602041b78ab68103386c50f803f16760c8c0408ba90ef2049c40687e701b6194456f8ab7049e09dc112832f0de502065ae80811746418470d4081943e2bec5d4803f16761de41918127101e1fe45c6939d045a0a9c5d48b3b0ef226ec1918127101a1f9c0c7849b091e3d9c5be8433049e2e9455b836f0102299c9bf8bad0dde316c169827681030c8c046403f9376287c04081ff007e048c50f87831752299c0898331006e0c6457d829515ba18f4043888b24be08b46178be703c2130c1df8ab704a22c7c1c28bad09360cf45be8ba5023e063a043c12314ce287c0898331006e0c6457d829515ba02f41ce86ad174604c43c187ef03ba059c0b48b1f174a095c915853f28864e94293878b0c2a1c9c2c584330ca500fe01f8b5c810326ec5d48ab70f060cc414a8619185a2e7456e8359163e2eb4378825106d6126c0c7925f174a2df43f68d23112a263433f8ca480fb2ea403ac49b16f901a6296803a80bb0e1400f9290807f0cc4677402f8cca168a00fc02f00ea017401f856513521cd4034844301022d74453801f0b062d3c2a18bdc803f007c32e865f00ba00fc39a8443135201d4017806901022d74453825d09de2dbc125856500620a840cb8655089a1884313846b1a0a17844a68b6d0d06469a03ac01f0cba01d4251829f00ba00fc39a838d053233743888cf506b200bc03482a10402042201fc03f00fa01d601780690a6500fe03e805d003e00bc034865d053e092c1508197016203cc36d84a3071a1c2401f8075010e2dbc5ae86892151021e7f88af880eb00fc00f824b005e01a403e865d0542065c02e80f30db60a7c1c684a3010e1c0c124846b01962c8c5ae403f80ba007c32e82a1032e03cc03e802f00d20a7c1c684a30e12092c05886db0e220d1c38181870062092432a808f021e01d401f809905d20b4c048929d1e3902667ce87d31eaa1904451409185a63dbc7a68f751eda134c0514075803e0a7c32e82a1032e0174079838d09460d1c017824b0db6061c38880b100d2092403a827105a6436c05380272159023e3168aa0810f01f401780690a5901f603e8081803e00bc02e80690cba0a840cb95551f7e03cc2218d3280fb01740178249003e195403e91a31e22470486990351bc6113c02b91b080fb007c150807d010218a404780b2810301f400f805d054238bc01780690886118a03ec02f1bc601f40408087011f017400f802f00d2197414f82a1032e030c40b8332810f00bc0348b6e8103048c02e83e7003e00bc03481d1042618a45be407d80fa1c3400f865d0cbe121a03ec01f053e1c3402e838d005e378c034824b05422d3c3108627020a0d0c384857080bb00bc034801f053e0204ac982a100ba08040c182490cba197c125865500fa02c4085804909d612ac0c3808f16de2cac47283f516d901f600f829f005e01a404080870c42189c08282a104020264ac9844d0492092c32a8031012201f204cd5930dd60c545478aa50b2221c2048c01f010e1884313810501020a6432e865f04961fa4133834b001e00540bd86992111021e040805d003e)))) (q (q (ReplayFast.packedGroup 6 0x40e07980cb0052007c07bd2b1078903ce06582a1032e0ff4079865d0bcd03ce06580290b6a01f400f80cb0052318477093770f0a032c0148f728197032c00f86e681970a6403e95d71abe04ac9018b3c812f2bc49b2408193da017203ec081012e10a414c8081003e01f412640978532020400f816d00fb3b0c03e8d5e810300a420e801f078a00a4150819702a101f6aeb86470a16178c32f95d70c8e0a7c14c80e3039604aa038c299281501063148395003e0dcc02087590e9a00a4038807d010206e429983eb114e12a2040c3730eb21d3429983eb099a12a203ec6290e120e32038c37300bb14cc0c64041803e00a4150816d0eb21d343ab86290c4e065c1c68a1504ae4ae42fa89ed0eae14cc00d80110542065ca4782d88053188431382a1032e0424014841d0082105a014c629003e110c1b9807107be11cc23786290876188431382a1258e197432f834908d6017414c841125fa00a41228d77036217da014d2c7032e007c014800905762c3459e817c80e301c431480f70532197c32e805d08220f7c239846f0876188431382a1032e007c3fe85c100fa33745208b4b073225b40ad929d048a035203ec1c523d22d2c1cc929c80e318a407b846f003e2dd4038809b177101c6314843b054200a202ec62908760f7c00f86270542065c239862100fa2142028c5f5003e197432f829905550106313801f02da14bc14c940b0cba197c2e44029813626dc019805d0bae007c020920d0c42025c208844306e6197432f829f053200a400f824d045a11341ac81970ffa17242e089ed19ba014400f8241010201c434189c280a3014404089ba812f007c12680330bae01049068621136e065c03ec65f0cba032c00f841b0bea0a642e2824303ce48c46be8a3c808300cc0cb801f07be010202ec033032e007c3148427008305441264033809e00cc41f8aa109ca1194247862308de35340cb85d7003e10a469283e500120104006800f002238e43c287e90e461cac03e82a512422e742998a07096e0b0c33d851100b901f62e28eb30be2215202ec01f0b2614dc3d78a54809f01f40198097035a104400f804f0bae00cc03e8097035a093403083f701e6065c8ca84c908de0f7c02e87591b3a2ffc2d285411792006c5ce81210982181c004803b0ce203060608a1f01eb0c9c5d54097809e0174046c7590ea21d7c00f824d0516218a027c04f00f9017603e83df0bae47e40048523006601f4311846f00c2065c2eb801f001201743f08e1b011a104407a8e39012d03d600f836d0499025e0cb810307c61ff2046c623003e106c12682cb0bea525c060405d801201f401980610bae188c0cb801f00ba16e424e867509920f6a02ec01f032e17148ca83ff03c6007c3bf8c0b25220174a14872320ce0aea03ec0610066175c00f8495295a264490684270fc2004400481e318160ffa020c4290ce220c475989e5026900ce02093b5085200249e7807d1a9a0fbc2eb94b9039a34545509353006631ec4da897680fb18cc23785d7297201046a683ef1a4a1e9c3f093b480830104319847308de175c31794b907de065c00f808d03f229c403e8b751e661b94303803b2382470c7d68f110d8603944e1408d812e18cc239846f0bae34540e694b9032e386c505870f14c600cc2b68dd3085e02344bb40978c66013e2eb83df23f101062eb863307be47e42eb94b90c660f7c239846f07de065c79980330e1e36d413080fb001100ce1f785d7039a18cc237803325aa11cc68a94b9009e1f843d38041299a0022027ce1b141605dc34483f2806718cc23785d7039a52e41f7803316ea4d4c4bf40338bae0fbc68a863308de11cc0048893270a52e400f83f312ee013cad180331c3605bc53886e50c0e35aa027c5d7003e0f7c9da848f0fc207ac0f183ff049a013c11440338c6611cc2378e190bae0734a5c83ef003e568c0198a7110ea0302019cf7126b21b9404b84111972111c2a490210f9a00cc81240c79d163b4c1388eb8810303947c38f7d1efe14ec7ac402d854a08f4016405396562dbc10084128043007c1264009803e008406a8009018e24c420c402180120084799809d0245008630194c50012175c00f91d700fe014c00983f1082211942398019004205042428197089a007c3878e1b02ee1cac3118b3526b21a1c040854f0481020610d8a6280a7531400f807f23ae180c02080090bae1b946928019032e01842428081049a042c06585f508e603d4247816f1c460a940298827115a181c676857081eb17d40cb840f03da05dc1f1903f08290206a62860300123494030801f23ae121400c81970dca01fc02085d701ea12549ac81770272188c0408216821f1064063c191006e0b8c166905a80130a840cb801f0cba197c0048247065213f46724009803e0354150810b08ca11cc3108041032e175c0638009091e165451e8e128013007c8eb82a1021618a448980c7003e475c06a819f0356002414c81490499031e00f91d701aa531430182a10216119423986290082065c2eb80f5122606ac14c80c68217007c06a94c500fe475c0458f8508be0502084c01f09fa110c6344107803e243453a40f9801a03e2082d3930a6200ea07ec7d1002503de2eb869106ba374a079c24d019617d4958848f048500fe14e803e8197016c20d408d803e1cc404686948187) (q (ReplayFast.packedGroup 6 0x1cc0c18aa10ff6358c0638b2b140e2b3c103888f00d231142e584f3049a208c54d926b2bae1eb400280951ef901ce00c81a4804b037c070829d048a4fac74e807900e6550485b8025226200d42e592ce8153044c2b740a7830615e203ec0a901dd01a67df806880bf281c5b683270209013e2ea93770b4a09aa020c04116d500d601a8edb003e3b9402782c70091013e01a804f1d76007c9f28b92806b013c75d93e7009e3aec01a801f1dca4fac04d807d1de500d60158ef3006a0094053802b1de6013c75d805f05b603ca053c025009e3aec00f8ee50bb21aec361937b1df9017e014804f1d7611342278b8b0c223bd2027c04f00be019c015405f809e002c00f80290c263b9416f82c505ae3bf476d91eb0baa0fb4338835328fa1054053404f809e3bcc112800b003e00a4772805f2aa202d416f82c505ae3bf476d803923d620ec3638027262e2b6202fc01f1dca117422d844f1d1a3be477a80f7017202ba027ced5004a007c015804f01be017c7469557089a117c995825f1df103de16e804881e7091476640ef82c20c1a070c29d01c20e5415080e11c3218cc00c93e71b1e251c5b78a07011e2d72070c01f053a1cac3988019034e31e401d86e5134d01f614e824500f9037628284d080fb092c1e8954700fa03746178d79134d037600c8df880fb4cf46fc841d0a5627b203cce9d27ce37c2039c2a100ce17649418e2080db04bc35186730cce0bd2032c375012609ea026c4b11e0900ce0918078804f233c4304025804a009c00f913d210a00cc01c82c505be44648c88443013a47f2019c01f05ae44f2012c025005200cc8b98027003e44f477d90851f2201b4879807d05ad009e04d85d9005245cc013844d089e18c4308917c804f091477d91730496009c9f58f90804f4304026913d01ca009caf1859b0b9e1e6c3d2919123f6208c9f2823510be012417884d92232132c8c1402b805200ca012c02b00be009401582a11f222aec22f83ef231a007c0fb4025805600947c8805f80323532012c02b004a017c03390f280bf01cc507802b01ba0124125913d1df6037c12290c100be1e7c3d4806508de463206ec0e1005501ce015824b227a177c77d814f260e0122015c02b22e6006406e801f005645cc150863303ee463422d80ee805745cc06f844d00e6430477d9559210a4304026802b089a037c00c92cf00c6173c3d2919110464f941ea80491cae046a039c0f722fa006407e917300ce43cc3058073087a03ca07ec47908f6575c8bb40f7a2e6091437490851df643cc036846d1f2103ce122908481df156c7c880290c662d3c06cc029003e006405980f102ea385409f4025803e421477d8025011244f4014808b08ca45f401980e500ce43cc27c860b118a0b7416f8009066a012441d919080fb3e440148067006645cc77d85130a2e430203dc33f01dd01e61e78395009101c6014863280b700a42ec92f880a3014c0288731013a1c94014801f00b60c849da405b8d26048c1e783710091014e20b804f803200a40274051969e00a4a5681d70916006424a802980e2016c02985d50cba0104014805104662112038c05b00a60104014865f0cba175402882a1032e007c30f84fd0e3e1704297884480b70104028841680a7010401480510836004c20b4041803e0104150819700a62424aaa82a1003e01040cb8053121200ec14f832480a7014415081970c420284183404180f201c4020404385a20fd2020c04300f2188431486270542007c03d829f0532051403e8053014e080421886eb16de2cacac9805b0826151433f83730082040a02dc0790c4e188414f805308621bac15082010c522dbcac9805b16d2157c5ae407d8c520a842ad857d16d22dbc59595930dde0b4497d407b8cba01e431482a1003e0a7cac7853306e610bc33f86eb14ae2dbc5958c630825010e32e865f0086079c214800880a70a840cb8842808701e4235865f053e01e4314843b08de353402980432b49014e31482a116de564c00f824d02661bac029867f06e6574203cc0fd00a20a840cb801f060e15ac323933f0922036403c8c61286a12c40b687530a6501e602883070c8e0a842b5831b032e0284312877d0dfa210c0714071805201ea02dc10d16dd014628e807d00a210440844051803e05b4079805100e201f400f85f500b62fdcaeb92b11c52102c014850718c20a6432e865f053e10c4a05876f01ee1e14150801f110a13dc3ca898b00f21b2426b8b7c8213014400f95d7080e05b4ad1800d0022289c00440f380e2110a028c07d003e01440b687c90499014603e80f31d8614142fa86470542065c00f80510c4e09cc2994103934e0492079c65f01e503de656838c81e7191c01480f30eae0a840cb83f9003e01f4139951c81e7007c03e841102da0a643238245264e0f64a8e807c80e301f400f8629088a03cc323816d13de01c2079c07d0c52111400f816d00fa18945fb87b9086101f61508197003e03cc07b807d09fa032e00f854f070101f6065810301ee03cc014807d0542468420e8635087604f429c89571cf253148f340f781e6032c014801f01ee032c0148109286a0a84059865d00fa065c32f91a1083a0a7ca40818b0876022c29c81eb11424ba4a93858914da0442084c0cb054219740cb862502064c9c1fc8d2f11921df400f841f02b9) (ReplayFast.packedGroup 6 0xa40278141020601040098071008a011c4c880570bb22e2c1e9806300fa1664994800d00220afc122874f003e105c23e8ecb01b9018e14a806180522ed42ec89910082045406b80db01ba105a02bc04f005201040098071008a011c3ab874f1322007c126805700e2013c014810300fa01840158045008e007c1268359005a1d5c3a787f1060a02ea030c01f049a00a40278141020601040098071008a011c3ab874f1322018401684170fe20c1403f80d508be4f1c29a8b7c80c309343ab874f00af08dc0e040478052007c49485ff0bc6040a022c04f005255f43af85ff285e007c3068071016a040c5c5824d170640640a0813d0b32225c1db828b008e00ac4c884171f8a12243b080451159011e014801f173a04f4126402b809e01c4042802b0c22015c91d857f01b100ae027802900e2007c0428b9d00fa01841448bdf008e01044db80df285e0584247840b0056040a030c01f168d013e01480fc8097007c12680290261011e01480f0808300a407e8039800a107201bc809052a50ca01ac029016100c608080a10581009e0148ba916fa126c01a4025805218bca5c8d28803304dc54f400380521a3438f813b0285000601881690062000c030802900820df4342816b0e1a01c4226814b27ce3e245f9907b1a2a175c8a6891d1036210424f8479004a0ee400c8001076e01ea012c061005200940648dde80334f9c0a582950096143c97e400380521c3470c8027006e000c00c80390d36011c154806707060572025c2d30e362fca023c1650001009e01881190069006629f8003806200a4012807d06de000c01c949d02cd000e0188029008200940868003003200c40978c21101e1fe402382f5054e0aa4033937f006204bc0138779178e146c025841d0dca092c00440478d4a011c025852b1bcd000e097802900820094610880d112a1f9c40787f910161de41b7839700fa1aec027888f00da000c39f81651949000e01480410e1a00943bc836f072e01cc03482f705ea000c33985e9054e019c37586ed0eb6387c127822704ed013e3a287410c760bdc17a8ca500c60b4c13b824f009d05a6047803482cf00d4473804682cb1a2401a404f845a3d9a015c68106c62b9c207400b8016013a002c0050055058e00288d8820f002c083402d800a00b2021c0050085033e00280ce8143002c050403d800a00f20afc00502dd03c600280f082bb00140ed415b800a06720abc00b06a5055600283aa82a3001410f4101800a04020a4c00b035d032600280c8828b002c1654143800a0c820a0c005037d04fe005831e827b001447c413b801624e209cc005092504de0028336826b002c12a4133801613b2098c0051791049e0058638824b00141ff41218016142208fc00b1c71046e002838e822b001410e411380160f8a088c00b02c5043600282008217002c42a410980163d72081c005027d03f6002883e81ef002c86c40f3800a2862077c00b0f2103ae002901c81d3002c55440e7801639aa070c00b1a31037e002895481a3002c2ac40cd800a282a063c00514c502e60028e1a816b002c63540b380161702057c00b19d902b60058b348153002c23f40a7800a30ca052c0050e1d027e00582a28133002c2584095800a4ed2049c00526b1022e00588c8811300140564085800a02ca03ec005054901e6002821080e7001446b4069800a234a033c0051329019600585c480c700144dc4061800a270a026c00512c5012e00289a4808f00144de4041800a270201cc005131d00d600289ba806300144b44027800a25f2012c0051331006600289c48017065c002c01f000a113414e8019060e2a84595892f01a2002c105933b014a027c14b8089004a2b4c3f28b11028e18dc4638df900d1009600c8040801700640208005053a29f400c8b2b15421de45228a57075e01940498813101608943e287eb052e2b4c126822d0502074c1e78192800b0a7400280191ca10016002809b000a002c00c8025004e022c018846f0542018465d8e9d2a8e0a84ad283e118ae00244b689b510660264474825a806332ec0348e9d2a8e0a8448885d70aae018462b896d0011009e00c8084804b26dc002400b803200144db800501160a7474e8aa100ce11bc6d293ab149e4a0caa04005853a002c0268005004a009c836914d05d215ba013c00b0062013400280b9004a019c00c80df2036009c75c904b20f641dc02b82930b9e41c440c92cf241e055c8204027804a406c005804d000a006406f8d1d1046052c07580e90f4a0354330806304461ce402381a480170134002802500ce002c02591d70072039c0138678806300c401280df00e644c483580352ace44ca039c019000a015ca8b8a0700fa02a452b404d8062001405c808900320a845b5804d28a61cc4066839116562dbc53e8a57258e1de40cd8b68809b2a24012824d052e013403984b301be44c454e803480630094033801901be0d64005824d052e00c4026807300f2452c77390e504de4d6c8a04079aaa2564404e8a4480e7009406f906d1d7241e4aad906e809b175400c95d7025617d4338804c8063001401280b9003200c4836907b20ee406c14984e90e2a207c43680a706e100c6012806705ca382413790ea800b00141ac8e9d00320dc4ac9820b03ee070a002c297004a00c474e954700ce006415080df16d6))) (q (ReplayFast.packedGroup 6 0x1dec05e402f8046004c311862b0052025400f802b005e02b405e402f8ce21c7c09d4023803e004c05f862b0c46285c3958723004600ae01480530129008e014800507960194a4b81e7011a4f9c2d180b880430edc0d58078803b00a400f91d70a6a00fc667401b8baa014401a401981ba00a400f8e15017a1cd4391872b0bc6042ca56951f0aa62d62004c0390042176400e8009003600a400f809b26524f9c122800f002201bc3f4802324620c34084830b0d621ad430881e9251e38cc07080d10031008e004801f0dca555400f80090dca16a401d4021803a002400f86e5003600a48eb80d5049a0544095802300424e142f780b6804748c464a8105042e021a010c24301f208a200ec01f007200243728295134e007c0c680098146002400985d5003600a400f803900421dfc311929103c20a5462180230b721274337865901de050c206801d06c9008e2ea800900260084311801f2522078401c81270e3e019409d95d500bd0086010800900521e0c6e94021803e002401083bf03c617540124021805200e404a40098072110c04e83710886027400f800914fa4f9411287310052012401189f9139a27740268b6b0ef203b2004c5d50052008400481290c61002622185d5003e188c09389a70886007c398809d003600acaa0844d004200243978fb504da007c398809d10c23692015c623003e4aac37994be8043006c2218731003e043a004c09b0011006e014801f003617640099329002200843389519005601f420a81570c26188c0ea86ad273500ae00d932900220084a8c867100261c0403086948043006c994801127ce007c04d824527d600a4015802f0042386499e841d057e4a3c719853d1a2605540a9402f8056006c00f86e527ce026c1228013004e02fca068867005e287c20e80f5020900ae00d801f0dca4f9c04d8013005602fc0e884a9083a0172015c01b003e1b94994801127ce026c2ec80290f0e008470c94b90b9200dc71984a9020900860148e190735006e015801b057a546415c8013008200e4010404180523864013c01f004d0086015801b2a32007c3728047004200ac00d82bd0cea16c42dc82b9245200a41468515281600740f48cf70506304c3958786804f02fc2cc401b8042011411d801f00560104025801b002248a4014828b052a009c2de85b1015204cc023c9ed0209009e010804504760104013862b0c460192013c02b0576011401082890e720a54145801b28aa03fc020804b245201e40138ec30a2a22dc3a7875726ee227c3408046808b00ac0108041002e00a4022404b802e00a4025804580fa090ca1285b9008a4e12025c28b052a0a2439c807900960684027404b81f6468491482b7026a012c45b825913da00a400f80910171012e958841a805700ac009804b00ae01840108029060a1c048d0939b0e320ee405e4061803e18ac3118065047e37ec0f080ff1815015e02580130052007c2dc8e190ce219ec08880bf173a488c3038123018200ea022c01f017e01ac2cc4037803e00a4098933d00fa004c37280bd008a032c70c8037012e015c2eb83df2972034a02bc0570372181c71983d680af01d421b404587160e5415986ff0c56188c057872b02b20192015c029008a00ac30980cf1ac1011602380130baa19c4022844b0e02012a022c01f00d60932015c013003e012c015824d0ce21c0403593768057012c00f801308da11d4196824d005623cc84789e710ce19ec60c92c70b32011463d8bb88057007c0154047803e1b9400f804700ae1bcc309801f04d2005400d885880af011c0ef801f0052018402b801f0c260a5413488090f821e12030c6132576007c030820d09420312030c029003e015e379807c808f007c0148057008e04c4126404780ae011c00f8029173a083470c824d0606249c0f5806109ee03ec60c40618052007c5ce8e19052a08340098439037a14f4237857d06b2219c6d3801880af011c00f802900ae2e7414a93851c3232f41264057803e0202027c02926be0aec2118e190e5604b2023c01f002600a40238e19017e09340278081052a1664a12404f808e19ec911801f00bd011e009801f008a011c02b80bf009e1e6202bc04516de2a845b68d9706fa0472027c011193d011e022801f005209343c281310d35011600f801300524bbc1268045024a0e2c0988395027a058c37f872b02262f2a022c02925de007c00983b707720a54435823f06060c14062842100ca18ac1c9834301c6218c244802b851a017a013c029267e0252009c005009e01c40098731008a00a4023801f004e078c948807d00c20492013c04f00e2004c0148041008a075c023801f082e1f8406e800d0456341a009c071009e011402387570e9e00a4a178041003e004c02b863f004e01f408d803f0056018c39b85850052264400f812311aa0aec0db406380521cd40a883c11bd100ae014803f003e18fc0f581e304524a4412688510e6a048c2ec8011027e168a013c041009e015c2958013005250bc4c88295004e17645da81152496105a013c29500e2007c02b863f009e011402387570e9e00a4092824d0472009c08b829a804f01040228071009e011c3a780570056004c295801f0c7e018c03c83c10052264439a858f004e0104009801f0a69018e3ab874f003e153c04189f105362df40a6889880af) (q (ReplayFast.packedGroup 5 0x1c0048029085e13c2003c003000a00a470c80130002005401281e30062039c247807d0016007c00494b908220074006844d00320914936932900b600442ad84c7006614fc01f858701863a8c37d8fd3140a06ec1c18bcf005a001a005c0010052007c1df874f0f06002c05e40158042000e0008033002618ac311801f0006047a006c017002600a400f802b001a005401b802f006a1844219862f27661c1a01ac0291c32007c9f9898d017900be00b802b001a004c00a8029270a3864363809927e5005637e8001005e10cc6938737292605e4a21400d802e004c01a80370072003421992c908ee0e4c01493851c32004c05581a32652027c00c400d80524e1400f92b1081e0934006801500b2015402d8681011100e600b802b006a105c01bc0291c320fbc2eb81cd27e500d6009801f0e62188c315811f006714bc004402b8026001400481070a61005e01580112652005a016c0e5029e056a003c00705923faa00bc0130af600ac00b8ce1003100ae00480130af600a470c928f08d2007c297803511d226341e68000802f004c234857b00524e14008801701ee00862ea85d9003300240028029003200240028001005218cc0188411003a0fec1fb8e19003e23a44c680212596123c25f84690b4600f2010c0a707b100760028009000200a4319803108220fdc00f93e700423ccc126802b036611a401480050012000401893e7003e008412684111e6600ac70c869b0f2a51544c693c7003900ae29f813080430024002802900330004a8e8030800b002401480b1000a0004014801f270a00643c1853f11d2576c1a288010c221c1c3174019800a00641dc8009003e31e200ccb6f16da1a14550837d003e44fc1938a06800b0024002802915fe146c5958b6f0032010c3688b6c803300a42ea8718800b2d74002958f0065001659580050d122dba002c005140e046419180070056008400c402b803e1c5a011c533001100660048029003e4f9c95e8e19071a135c1d68125028d00060148095003200a470c8ce5270a00140048001019a02e4079808f268a102c20b4001803200a470c8ce5003e02f401180cd014a03cc04983270001008e01480b90052006470c8ce5017a0d64004851b003e033407580f30126023c08c832702961eec1d38f88803300a405280190e620274063802327ca0e7c05c4023803202743988023003e048c0874019802600a404a8023006e18ac00c802b0e4600a404a802f0026188c315801f07960234016824d01660a0c8cd4019800a00249f58417265200340078018806f007c0db93e723ad00be01487250e5600da011c029012a008c0178725006f) (ReplayFast.packedGroup 3 0x26000c0028007005201f4000800b001218ac201808b0ca205240a281130271001e0098003000a188c31580010016100c0328007001200343468532801b004c00180050002188c003862b0016100c04584050efe048400484ff003e02fc241949309122e74032850701d2009c39b867d076e1ce40628181001e01dcad2400b803e000c00980050052000499f807d02861dfcaed80130006008c003c0010012113401483f70036057a002c001005200141fb80308007004c0148003000a000470c8031002a52e40e680e7004a123c0f1807d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41362 : (runProg 6 (evenMask 217) (s41362,get4 s41362 0) p41362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h48 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s41362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7114,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z5010 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1801,(R Z5982 u68 68),Z1801,Z1801⟩,⟨(R (R Z2672 u20 20) u36 36),Z6540,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7243,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z5350 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2003,(R Z6092 u116 116),Z2003,Z2003⟩,⟨Z2968,(R Z6708 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4298 u48 48) u86 86) u112 112),Z7479,(R u65 Z447 65)⟩,⟨Z1377,(R (R Z5643 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2218,Z6211,Z2218,Z2218⟩,⟨(R u127 Z3162 127),(R Z6844 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R Z4786 u86 86),Z7718,Z669⟩,⟨Z1520,(R Z5801 u106 106),Z1520,Z1520⟩,⟨Z2394,Z6416,Z2394,Z2394⟩,⟨(R u127 Z3295 127),Z6976,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7141,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5040 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R Z6011 u68 68),Z1873,Z1873⟩,⟨(R u118 Z2782 118),Z6579,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z277,Z3863,Z7282,Z277⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6125,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u63 Z3025 63),(R Z6737 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4534,Z7604,(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5694 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2252,Z6244,Z2252,Z2252⟩,⟨(R u118 Z3211 118),Z6890,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z704,(R (R Z4861 u36 36) u106 106),Z7758,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5834 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6452,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,Z7011,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,Z7176,(R u65 Z70 65)⟩,⟨Z963,(R (R Z5134 u48 48) u112 112),Z963,Z963⟩,⟨Z1913,Z6036,Z1913,Z1913⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3886,(R Z7350 u116 116),(R u15 Z314 15)⟩,⟨Z1287,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1287,Z1287⟩,⟨(R Z2131 u106 106),Z6151,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3085,(R Z6759 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4636 u48 48) u112 112),Z7643,(R u79 Z556 79)⟩,⟨Z1479,(R (R Z5739 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2318,Z6291,Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z6911,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,(R (R Z4898 u48 48) u112 112),(R Z7843 u116 116),Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5871 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6480,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,Z7045,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3727,Z7218,(R Z163 u36 36)⟩,⟨Z1048,(R (R Z5161 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1942,Z6066,Z1942,Z1942⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨Z354,(R (R Z4060 u76 76) u86 86),Z7422,Z354⟩,⟨(R u26 Z1304 26),(R (R Z5505 u48 48) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2149,Z6182,Z2149,Z2149⟩,⟨(R Z3119 u116 116),(R (R Z6815 u68 68) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z618,(R Z4740 u76 76),Z7678,Z618⟩,⟨Z1504,(R (R Z5772 u36 36) u106 106),Z1504,Z1504⟩,⟨Z2355,Z6328,Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z6941,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1757,Z5939,Z1757,Z1757⟩,⟨Z2594,Z6512,Z2594,Z2594⟩,⟨Z3506,Z7071,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7119,(R u1 Z15 1)⟩,⟨(R u15 Z766 15),(R (R Z5019 u36 36) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z5988 u68 68),Z1813,Z1813⟩,⟨(R u49 Z2717 49),Z6552,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z247,Z3829,Z7249,Z247⟩,⟨(R u88 Z1161 88),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2022,Z6102,Z2022,Z2022⟩,⟨(R u26 Z2984 26),(R Z6718 u68 68),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z455,(R Z4306 u86 86),Z7567,Z455⟩,⟨Z1387,(R Z5656 u106 106),Z1387,Z1387⟩,⟨Z2225,Z6216,Z2225,Z2225⟩,⟨(R u127 Z3166 127),(R Z6862 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z686,(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z7724 u116 116),Z686⟩,⟨Z1542,(R (R Z5812 u48 48) u112 112),Z1542,Z1542⟩,⟨(R Z2398 u112 112),Z6426,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3317,Z6981,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7151,(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1892,(R Z6016 u68 68),Z1892,Z1892⟩,⟨(R u118 Z2793 118),Z6588,(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨Z288,Z3873,Z7289,Z288⟩,⟨(R u26 Z1236 26),(R Z5384 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2084,Z6130,Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6742 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4566 u36 36),Z7623,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1413,(R (R Z5710 u36 36) u106 106),Z1413,Z1413⟩,⟨(R (R Z2267 u36 36) u48 48),Z6255,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u118 Z3217 118),Z6896,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z708,Z4868,(R Z7763 u116 116),Z708⟩,⟨(R Z1627 u24 24),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2520 49),Z6458,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3375,Z7023,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,Z7189,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1922,Z6043,Z1922,Z1922⟩,⟨(R u127 Z2846 127),Z6626,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3986 u86 86),Z7361,(R u15 Z320 15)⟩,⟨(R u26 Z1292 26),(R (R Z5439 u48 48) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2137,Z6156,Z2137,Z2137⟩,⟨Z3092,(R Z6766 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z569,(R (R Z4678 u48 48) u112 112),Z7648,Z569⟩,⟨Z1490,(R (R Z5749 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2330,Z6304,Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z6916,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4905 u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5883,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6491,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7050 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3742,Z7226,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),(R Z5177 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 Z1958 118),Z6071,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2932 49),(R Z6680 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4146,(R Z7431 u116 116),(R u88 Z382 88)⟩,⟨(R u26 Z1308 26),(R (R Z5604 u48 48) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2153,Z6190,Z2153,Z2153⟩,⟨(R Z3123 u116 116),(R Z6821 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4747 u48 48) u76 76) u112 112),Z7684,(R u15 Z622 15)⟩,⟨Z1508,(R (R (R Z5779 u36 36) u48 48) u112 112),Z1508,Z1508⟩,⟨Z2365,(R Z6338 u116 116),Z2365,Z2365⟩,⟨(R u127 Z3262 127),Z6959,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z5956 u68 68),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6518,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,Z7096,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7124,(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5026 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1846,(R Z5994 u68 68),Z1846,Z1846⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6559 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z263,Z3842,Z7256,Z263⟩,⟨Z1171,(R Z5364 u86 86),Z1171,Z1171⟩,⟨(R Z2028 u104 104),Z6108,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3012 u106 106),(R Z6726 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z470,Z4423,Z7578,Z470⟩,⟨Z1392,(R (R (R Z5668 u36 36) u48 48) u112 112),Z1392,Z1392⟩,⟨Z2236,(R Z6222 u116 116),Z2236,Z2236⟩,⟨Z3189,(R Z6874 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z691,Z4836,(R Z7731 u116 116),Z691⟩,⟨(R Z1550 u86 86),(R Z5817 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6434,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z6989 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7162,(R u1 Z42 1)⟩,⟨(R Z939 u20 20),(R (R Z5078 u36 36) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1897,(R Z6026 u68 68),Z1897,Z1897⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6598,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z296 u86 86),Z3877,Z7296,(R Z296 u86 86)⟩,⟨Z1273,(R Z5388 u86 86),Z1273,Z1273⟩,⟨Z2104,Z6136,Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z6747 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4575 u36 36) u48 48) u112 112),Z7633,(R u15 Z519 15)⟩,⟨(R u84 Z1438 84),(R Z5718 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6264,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u118 Z3221 118),Z6901,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z712,(R (R Z4872 u48 48) u112 112),Z7808,Z712⟩,⟨(R Z1631 u24 24),(R (R Z5857 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z6464,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7033,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,Z7196,(R u1 Z104 1)⟩,⟨Z1025,(R Z5148 u36 36),Z1025,Z1025⟩,⟨(R u40 Z1926 40),Z6054,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2852 127),Z6656,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4030,Z7387,(R u79 Z335 79)⟩,⟨(R u26 Z1296 26),(R (R Z5466 u36 36) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2141,Z6166,Z2141,Z2141⟩,⟨Z3100,(R Z6780 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z580,(R (R Z4710 u48 48) u112 112),Z7656,Z580⟩,⟨Z1495,(R Z5759 u36 36),Z1495,Z1495⟩,⟨Z2342,Z6311,Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z6921,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4913 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5903,Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z6496,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z7057,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3763,Z7230,(R u1 Z211 1)⟩,⟨Z1082,(R (R Z5188 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,⟨(R u113 Z2947 113),(R Z6690 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4263 u86 86),Z7440,(R u1 Z414 1)⟩,⟨Z1343,(R Z5615 u36 36),Z1343,Z1343⟩,⟨Z2157,Z6196,Z2157,Z2157⟩,⟨(R u63 Z3128 63),(R Z6828 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4757,Z7693,(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),(R Z5786 u36 36),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2369 u48 48),Z6402,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3266 63),Z6966,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R Z5962 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6524 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R Z7104 u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7132,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5999 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2743 113),Z6568,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z271,Z3858,Z7268,Z271⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5371 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2040 40),Z6120,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6731 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z475 26),Z4466,(R Z7585 u116 116),(R u26 Z475 26)⟩,⟨(R u26 Z1397 26),Z5678,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2241,Z6231,Z2241,Z2241⟩,⟨(R Z3199 u54 54),Z6884,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z696,(R (R Z4855 u48 48) u112 112),Z7744,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5824 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6446,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,Z6996,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7167 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z949 84),(R Z5086 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1905,Z6031,Z1905,Z1905⟩,⟨Z2806,Z6608,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3882,Z7338,Z300⟩,⟨(R Z1282 u90 90),(R (R Z5401 u86 86) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2109,Z6146,Z2109,Z2109⟩,⟨Z3068,(R Z6752 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4606 u48 48) u112 112),Z7638,(R u15 Z531 15)⟩,⟨Z1468,(R (R Z5728 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2302,Z6276,Z2302,Z2302⟩,⟨(R u63 Z3232 63),Z6906,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R (R Z4879 u48 48) u112 112),Z7836,Z716⟩,⟨(R u88 Z1647 88),(R (R Z5864 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),Z6474,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z7041,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7201,(R u65 Z129 65)⟩,⟨Z1033,Z5157,Z1033,Z1033⟩,⟨Z1933,Z6060,Z1933,Z1933⟩,⟨(R u40 Z2876 40),(R Z6663 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z344 79),Z4038,Z7412,(R u79 Z344 79)⟩,⟨(R u26 Z1300 26),(R (R Z5484 u48 48) u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2145,Z6172,Z2145,Z2145⟩,⟨Z3110,(R Z6806 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z588,(R (R Z4735 u76 76) u86 86),Z7666,Z588⟩,⟨Z1500,(R (R Z5768 u36 36) u106 106),Z1500,Z1500⟩,⟨Z2347,Z6318,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z6934,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4939 u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1736 u36 36),Z5915,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6503,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3496,Z7064,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3773,(R Z7235 u116 116),(R u65 Z226 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5323 u48 48) u86 86) u112 112),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1977,Z6087,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6699,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4279 u86 86),Z7452,(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5628 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2203,Z6202,Z2203,Z2203⟩,⟨(R u127 Z3151 127),(R Z6835 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4762,Z7707,(R u79 Z657 79)⟩,⟨Z1516,(R Z5796 u106 106),Z1516,Z1516⟩,⟨(R Z2374 u48 48),Z6410,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3273 63),Z6971,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5002 u36 36) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1797,(R Z5970 u68 68),Z1797,Z1797⟩,⟨Z2658,Z6535,Z2658,Z2658⟩,⟨Z3575,Z7109,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7115 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R Z5012 u36 36) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R Z5984 u68 68),Z1808,Z1808⟩,⟨(R (R Z2673 u20 20) u36 36),Z6547,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,Z7244,(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R Z5352 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,Z6098,Z2015,Z2015⟩,⟨Z2977,(R Z6713 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4299 u48 48) u86 86) u112 112),(R Z7483 u116 116),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5649 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2219,Z6212,Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z6847 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4787 u86 86),(R Z7720 u116 116),Z671⟩,⟨Z1529,(R (R Z5803 u48 48) u112 112),Z1529,Z1529⟩,⟨(R (R Z2395 u106 106) u112 112),Z6418,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),Z6977,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7144,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z6012 u68 68),Z1885,Z1885⟩,⟨(R u118 Z2787 118),Z6580,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨Z282,Z3864,Z7283,Z282⟩,⟨(R u88 Z1228 88),(R (R Z5380 u36 36) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6126,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u63 Z3031 63),(R Z6738 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4538 u48 48) u112 112),Z7611,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1406 26),(R (R Z5703 u48 48) u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2258,Z6248,Z2258,Z2258⟩,⟨(R u118 Z3212 118),Z6891,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z705,(R Z4863 u36 36),Z7759,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2516 49),Z6454,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7177,(R u65 Z71 65)⟩,⟨Z969,Z5136,Z969,Z969⟩,⟨Z1918,Z6039,Z1918,Z1918⟩,⟨(R u127 Z2834 127),(R Z6618 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3911 u86 86),Z7352,(R u15 Z315 15)⟩,⟨(R u26 Z1289 26),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2133 u106 106),Z6152,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,(R Z6760 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4657 u48 48) u106 106) u112 112),Z7644,(R u79 Z557 79)⟩,⟨Z1480,(R (R Z5743 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2326,Z6292,Z2326,Z2326⟩,⟨(R u63 Z3239 63),Z6912,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z721,(R (R Z4899 u48 48) u112 112),Z7845,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5872,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6482 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7047,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3729,Z7222,(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,(R (R Z5168 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1955,Z6067,Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z6675,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,(R (R (R Z4106 u48 48) u76 76) u112 112),Z7423,Z364⟩,⟨(R u26 Z1305 26),Z5596,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2150,Z6184,Z2150,Z2150⟩,⟨Z3120,(R Z6817 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4741 u36 36) u76 76),(R Z7679 u116 116),(R u15 Z619 15)⟩,⟨(R u26 Z1505 26),(R (R Z5773 u36 36) u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2356,Z6331,Z2356,Z2356⟩,⟨(R u127 Z3259 127),Z6942,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1759 u106 106),(R Z5942 u116 116),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2595 49),Z6514,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R Z7079 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7120,(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z5022 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,(R Z5990 u68 68),Z1814,Z1814⟩,⟨(R u49 Z2719 49),Z6555,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z255,Z3830,Z7251,Z255⟩,⟨(R u88 Z1162 88),(R Z5361 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),Z6103,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,(R Z6719 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z459,(R Z4308 u86 86),Z7573,Z459⟩,⟨Z1388,(R (R Z5659 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2229,Z6218,Z2229,Z2229⟩,⟨Z3175,(R Z6869 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z688,(R Z4797 u86 86),Z7726,Z688⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5813 u48 48) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6428,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3318,Z6982,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7158,(R u1 Z39 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5052 u48 48) u76 76) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1893,(R (R Z6018 u68 68) u116 116),Z1893,Z1893⟩,⟨(R u118 Z2796 118),(R Z6590 u116 116),(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z291,Z3874,(R Z7291 u116 116),Z291⟩,⟨(R u26 Z1238 26),(R Z5385 u86 86),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2086,Z6131,Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z6743 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4568 u36 36),Z7626,(R u15 Z513 15)⟩,⟨(R u84 Z1425 84),(R (R (R Z5713 u36 36) u48 48) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2276,Z6256,Z2276,Z2276⟩,⟨(R u118 Z3218 118),Z6897,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z709,(R Z4869 u106 106),Z7765,Z709⟩,⟨(R Z1628 u24 24),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z6459,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7026,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3699,Z7190,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5144 u48 48) u112 112),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6627,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3998,Z7365,(R u79 Z328 79)⟩,⟨(R u26 Z1293 26),(R Z5447 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2138,(R Z6158 u116 116),Z2138,Z2138⟩,⟨Z3093,(R Z6767 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z576,(R (R Z4680 u48 48) u112 112),(R Z7649 u116 116),Z576⟩,⟨Z1491,(R (R Z5754 u36 36) u106 106),Z1491,Z1491⟩,⟨Z2338,Z6306,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6917,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4910 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5886,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6492,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z7052,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z194,Z3745,Z7227,Z194⟩,⟨(R Z1074 u86 86),(R (R Z5179 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1959,Z6072,Z1959,Z1959⟩,⟨(R u113 Z2940 113),Z6686,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4174 u48 48) u112 112),Z7433,(R u88 Z393 88)⟩,⟨(R u26 Z1309 26),Z5606,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2154,Z6192,Z2154,Z2154⟩,⟨Z3124,(R Z6824 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R Z4748 u76 76),Z7689,(R u15 Z630 15)⟩,⟨Z1509,(R (R (R Z5783 u36 36) u48 48) u112 112),Z1509,Z1509⟩,⟨Z2366,(R Z6340 u116 116),Z2366,Z2366⟩,⟨(R u127 Z3263 127),Z6960,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4979 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z5958 u68 68),Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6519,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7125 u116 116),(R u65 Z22 65)⟩,⟨Z811,(R Z5027 u76 76),Z811,Z811⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5995 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6560 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z267,Z3843,Z7260,Z267⟩,⟨Z1181,(R (R Z5366 u86 86) u106 106),Z1181,Z1181⟩,⟨Z2029,Z6111,Z2029,Z2029⟩,⟨(R Z3013 u90 90),(R Z6727 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u26 Z471 26),Z4426,Z7580,(R u26 Z471 26)⟩,⟨Z1393,(R Z5671 u36 36),Z1393,Z1393⟩,⟨Z2237,(R Z6223 u116 116),Z2237,Z2237⟩,⟨Z3193,(R Z6877 u68 68),Z3193,Z3193⟩⟩,⟨⟨Z692,Z4837,Z7733,Z692⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5818 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6436,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z6991,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7163,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z5079 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R Z6027 u68 68),Z1899,Z1899⟩,⟨(R u118 (R Z2803 u86 86) 118),Z6599,(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩⟩,⟨⟨(R Z297 u86 86),Z3879,Z7321,(R Z297 u86 86)⟩,⟨Z1274,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1274,Z1274⟩,⟨Z2105,Z6138,Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z6748 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4576 u36 36) u48 48) u112 112),Z7634,(R u15 Z524 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5721 u48 48) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6271,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3222,Z6902,Z3222,Z3222⟩⟩,⟨⟨Z713,(R Z4876 u106 106),Z7811,Z713⟩,⟨(R u88 Z1643 88),(R (R Z5858 u48 48) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,(R Z7035 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,Z7197,(R u65 Z126 65)⟩,⟨Z1026,(R (R Z5150 u36 36) u106 106),Z1026,Z1026⟩,⟨(R u40 Z1928 40),Z6056,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2855,Z6658,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4033 u48 48) u112 112),Z7388,(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R (R (R Z5469 u36 36) u48 48) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2142,Z6167,Z2142,Z2142⟩,⟨Z3101,(R Z6781 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z581,(R (R Z4714 u48 48) u112 112),Z7659,Z581⟩,⟨Z1496,(R Z5760 u36 36),Z1496,Z1496⟩,⟨Z2343,Z6312,Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z6927,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4914 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u36 36),Z5907,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2551 49),Z6498,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3765,Z7232,(R u1 Z213 1)⟩,⟨Z1084,(R (R Z5189 u48 48) u112 112),Z1084,Z1084⟩,⟨(R u118 Z1969 118),Z6083,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2952 113),(R Z6691 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4266 u86 86),(R Z7441 u116 116),(R u1 Z415 1)⟩,⟨Z1355,Z5619,Z1355,Z1355⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R Z6829 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4758 u36 36),(R Z7694 u116 116),(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),(R Z5788 u36 36),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2370 u48 48),Z6404,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3268 63),Z6967,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4989 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z5963 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6530,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3564,Z7106,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7133,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5035 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6000 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z6571,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z272,Z3859,(R Z7269 u116 116),Z272⟩,⟨(R u88 Z1218 88),(R Z5372 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2046 40),Z6122,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6733 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z478 26),Z4470,Z7587,(R u26 Z478 26)⟩,⟨(R u26 Z1398 26),(R (R Z5683 u48 48) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2242,Z6232,Z2242,Z2242⟩,⟨Z3200,Z6885,Z3200,Z3200⟩⟩,⟨⟨Z697,Z4857,Z7754,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5828 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6447,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,Z7169,(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R Z5123 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1906,Z6032,Z1906,Z1906⟩,⟨(R u63 Z2814 63),Z6611,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3883,Z7343,(R u15 Z302 15)⟩,⟨(R Z1283 u90 90),(R (R Z5402 u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2121,Z6147,Z2121,Z2121⟩,⟨Z3071,(R Z6753 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4607 u48 48) u112 112),Z7639,(R u79 Z550 79)⟩,⟨Z1470,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1470,Z1470⟩,⟨Z2303,Z6280,Z2303,Z2303⟩,⟨(R u63 Z3234 63),Z6907,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z7837 u116 116),Z717⟩,⟨(R u88 Z1649 88),(R (R Z5865 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2533 113),Z6475,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,Z7042,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,Z7215,(R u65 Z130 65)⟩,⟨Z1038,(R Z5158 u106 106),Z1038,Z1038⟩,⟨(R u40 Z1935 40),Z6062,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6664 u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z346 79),Z4042,Z7413,(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),(R Z5489 u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2146,Z6174,Z2146,Z2146⟩,⟨Z3113,(R Z6807 u68 68),Z3113,Z3113⟩⟩,⟨⟨Z589,(R Z4736 u76 76),Z7673,Z589⟩,⟨(R u26 Z1501 26),(R (R Z5769 u36 36) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2348,Z6319,Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z6935,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4941 u76 76) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1737,Z5918,Z1737,Z1737⟩,⟨(R u113 Z2575 113),Z6504,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,Z7067,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,Z7237,(R u65 Z227 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5340 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z1978 40),Z6088,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2958 113),Z6700,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4286 u86 86) u106 106),Z7456,(R u65 Z440 65)⟩,⟨Z1370,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1370,Z1370⟩,⟨Z2212,Z6203,Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4763,Z7708,(R u79 Z658 79)⟩,⟨(R u26 Z1517 26),(R Z5797 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2382,Z6411,Z2382,Z2382⟩,⟨(R u127 Z3291 127),Z6972,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5003 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R Z5972 u68 68),Z1798,Z1798⟩,⟨(R Z2668 u36 36),Z6536,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3578,Z7110,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7117,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z5986 u68 68),Z1809,Z1809⟩,⟨Z2700,Z6548,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7245 u116 116),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R Z5354 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,Z6099,Z2016,Z2016⟩,⟨(R u26 Z2978 26),(R Z6714 u68 68),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4300 u48 48) u86 86) u112 112),Z7485,(R u65 Z450 65)⟩,⟨Z1382,(R Z5653 u36 36),Z1382,Z1382⟩,⟨Z2223,Z6214,Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R Z6855 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z678,(R Z4788 u86 86),Z7722,Z678⟩,⟨Z1530,(R (R Z5807 u48 48) u112 112),Z1530,Z1530⟩,⟨(R (R Z2396 u106 106) u112 112),Z6419,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3299 127),Z6978,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7148,(R u1 Z36 1)⟩,⟨Z864,(R (R (R Z5047 u48 48) u76 76) u112 112),Z864,Z864⟩,⟨Z1886,(R Z6014 u68 68),Z1886,Z1886⟩,⟨(R u118 Z2790 118),Z6584,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z284,Z3866,(R Z7284 u116 116),Z284⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5381 u36 36) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),Z6127,(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R u63 Z3037 63),(R Z6739 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4550,Z7619,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1407 26),(R (R Z5704 u48 48) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6250,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u118 Z3214 118),Z6893,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z706,(R (R (R Z4864 u36 36) u48 48) u112 112),(R Z7760 u116 116),Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),Z6455,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3359,Z7015,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3692,Z7180,(R Z87 u68 68)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5138 u36 36),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1919,Z6040,Z1919,Z1919⟩,⟨(R u127 Z2837 127),(R Z6619 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z3959 u48 48) u112 112),Z7356,(R u15 Z317 15)⟩,⟨(R u26 Z1290 26),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2134 u106 106),Z6154,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3087,(R (R Z6761 u68 68) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4658 u48 48) u106 106) u112 112),Z7646,(R Z562 u76 76)⟩,⟨Z1481,(R (R Z5747 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2327,Z6298,Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z6913,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z722,(R (R Z4900 u48 48) u112 112),(R Z7847 u116 116),Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5879,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6484 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7048,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3730,Z7223,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),(R Z5173 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 Z1956 118),Z6068,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2921 49),Z6676,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4126 u86 86),Z7424,(R u40 Z366 40)⟩,⟨(R u26 Z1306 26),(R Z5598 u36 36),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R Z3121 u116 116),(R Z6818 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4744 u76 76) u106 106),Z7681,(R u15 Z620 15)⟩,⟨(R u26 Z1506 26),(R Z5774 u36 36),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2357,Z6335,Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R Z6943 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4950 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u106 106),(R Z5954 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2596 49),Z6515,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3527,Z7081,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7122,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z5023 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1815,(R Z5991 u68 68),Z1815,Z1815⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6556,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z261,Z3831,Z7253,Z261⟩,⟨(R u88 Z1165 88),(R Z5362 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2025 u104 104),Z6104,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,(R Z6720 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u26 Z462 26),(R Z4310 u86 86),Z7574,(R u26 Z462 26)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨Z2230,Z6219,Z2230,Z2230⟩,⟨Z3177,(R Z6870 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z689,Z4827,(R Z7727 u116 116),Z689⟩,⟨(R (R Z1548 u86 86) u90 90),Z5814,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2401,Z6430,Z2401,Z2401⟩,⟨Z3319,Z6987,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7159,(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z5053 u48 48) u76 76) u112 112),Z917,Z917⟩,⟨Z1894,(R (R Z6019 u68 68) u116 116),Z1894,Z1894⟩,⟨(R u118 Z2800 118),(R Z6591 u116 116),(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3875,Z7294,(R Z294 u86 86)⟩,⟨(R u26 Z1241 26),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2095,Z6132,Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6744 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4573 u36 36) u48 48) u112 112),Z7629,(R u15 Z517 15)⟩,⟨Z1427,(R Z5715 u36 36),Z1427,Z1427⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6259,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3219,(R Z6898 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z710,Z4870,(R Z7767 u116 116),Z710⟩,⟨Z1629,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7027,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,Z7191,(R u1 Z91 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5146,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1924,Z6051,Z1924,Z1924⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,Z7373,(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),(R (R Z5460 u48 48) u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2139,(R Z6159 u116 116),Z2139,Z2139⟩,⟨Z3094,(R Z6768 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z578,(R (R Z4694 u48 48) u112 112),Z7651,Z578⟩,⟨Z1492,(R Z5755 u36 36),Z1492,Z1492⟩,⟨Z2339,Z6308,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z6919,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4911 u36 36) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5890,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6494,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z7053,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3746,Z7228,(R u1 Z200 1)⟩,⟨Z1075,(R (R Z5183 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u118 Z1960 118),Z6079,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2943 113),Z6687,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4186,Z7434,(R (R Z401 u68 68) u104 104)⟩,⟨(R u26 Z1311 26),(R (R Z5610 u36 36) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2155,Z6194,Z2155,Z2155⟩,⟨(R u63 Z3126 63),(R Z6825 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4749 u76 76),Z7691,(R u15 Z634 15)⟩,⟨Z1510,(R (R (R Z5784 u36 36) u48 48) u112 112),Z1510,Z1510⟩,⟨Z2367,Z6346,Z2367,Z2367⟩,⟨Z3264,Z6961,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R Z4980 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z5959 u68 68),Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6520,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,Z7098,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7127,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5996 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2738 113),Z6566,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z269,Z3847,Z7264,Z269⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5367 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2033 40),Z6112,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6728 u68 68) u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z472,Z4450,Z7583,Z472⟩,⟨Z1394,Z5674,Z1394,Z1394⟩,⟨Z2238,(R Z6224 u116 116),Z2238,Z2238⟩,⟨Z3196,(R Z6880 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z694,(R (R Z4845 u48 48) u112 112),Z7736,Z694⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z6993,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7164 u116 116),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R Z5081 u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1900,(R Z6028 u68 68),Z1900,Z1900⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6600,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R Z298 u86 86),Z3880,Z7331,(R Z298 u86 86)⟩,⟨Z1277,(R (R Z5398 u86 86) u106 106),Z1277,Z1277⟩,⟨Z2107,Z6139,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6749 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4593 u106 106),Z7635,(R u15 Z525 15)⟩,⟨Z1447,Z5723,Z1447,Z1447⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨(R u118 Z3223 118),Z6904,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z714,Z4877,(R Z7816 u116 116),Z714⟩,⟨Z1645,(R (R Z5859 u48 48) u112 112),Z1645,Z1645⟩,⟨(R u113 Z2529 113),Z6471,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7038,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7198,(R u65 Z127 65)⟩,⟨Z1027,(R Z5152 u36 36),Z1027,Z1027⟩,⟨Z1929,Z6058,Z1929,Z1929⟩,⟨Z2859,Z6659,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4034 u48 48) u112 112),(R Z7389 u116 116),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),(R (R Z5477 u48 48) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2143,Z6168,Z2143,Z2143⟩,⟨Z3107,(R Z6782 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z582,(R (R Z4718 u48 48) u112 112),Z7662,Z582⟩,⟨Z1497,(R Z5762 u36 36),Z1497,Z1497⟩,⟨Z2344,Z6314,Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z6931,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4916 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1734 u36 36),Z5911,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6499,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3489,Z7060,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3767,Z7233,(R u65 Z221 65)⟩,⟨Z1093,(R Z5315 u86 86),Z1093,Z1093⟩,⟨(R u118 Z1970 118),Z6084,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2953 113),(R Z6692 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4267 u86 86),Z7443,(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5621 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2191,Z6199,Z2191,Z2191⟩,⟨(R u63 Z3139 63),(R Z6831 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4760,Z7696,(R u79 Z648 79)⟩,⟨Z1514,(R Z5789 u106 106),Z1514,Z1514⟩,⟨(R Z2372 u48 48),Z6406,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3269 63),(R Z6968 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4995 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z5964 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z6531,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7107,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7134 u116 116),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6007 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),Z6572,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z273,Z3860,Z7271,Z273⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5373 u36 36) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6123,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3018,(R Z6735 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z481,(R (R Z4498 u48 48) u112 112),Z7593,Z481⟩,⟨Z1400,(R Z5688 u106 106),Z1400,Z1400⟩,⟨Z2245,Z6236,Z2245,Z2245⟩,⟨(R Z3201 u54 54),Z6888,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z702,Z4858,Z7755,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5832 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,Z7000,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z7171 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),Z5127,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1911,Z6034,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6612,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,Z7345,(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2125,Z6148,Z2125,Z2125⟩,⟨Z3073,(R Z6754 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4610,(R Z7640 u116 116),(R u79 Z551 79)⟩,⟨Z1471,(R Z5736 u106 106),Z1471,Z1471⟩,⟨Z2304,(R Z6284 u116 116),Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z6908,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R (R Z4890 u48 48) u112 112),Z7839,Z718⟩,⟨(R u88 Z1650 88),(R (R Z5869 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2534 113),Z6476,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z7043,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3725,Z7216,(R Z139 u68 68)⟩,⟨Z1039,Z5159,Z1039,Z1039⟩,⟨(R u40 Z1937 40),Z6063,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6670,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z349,Z4046,Z7417,Z349⟩,⟨(R u26 Z1302 26),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2147,Z6175,Z2147,Z2147⟩,⟨Z3116,(R Z6808 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z590,(R Z4738 u76 76),Z7674,Z590⟩,⟨Z1502,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z1502,Z1502⟩,⟨Z2353,Z6320,Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z6936,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1750,Z5923,Z1750,Z1750⟩,⟨(R u113 Z2576 113),Z6510,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3500,Z7069,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3793,Z7238,(R u65 Z232 65)⟩,⟨Z1129,(R Z5341 u86 86),Z1129,Z1129⟩,⟨(R u40 Z1981 40),(R Z6090 u116 116),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2961,(R Z6706 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R Z4290 u86 86),Z7457,(R u65 Z441 65)⟩,⟨Z1371,(R Z5636 u106 106),Z1371,Z1371⟩,⟨Z2214,Z6204,Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z6838 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4764 u48 48) u112 112),(R Z7709 u116 116),(R u79 Z659 79)⟩,⟨(R u26 Z1518 26),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2383,Z6412,Z2383,Z2383⟩,⟨(R u127 Z3292 127),Z6973,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,(R (R Z5005 u76 76) u106 106),Z758,Z758⟩,⟨Z1799,(R Z5978 u68 68),Z1799,Z1799⟩,⟨(R (R Z2670 u20 20) u36 36),Z6538,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3579,Z7112,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7118,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1812,(R Z5987 u68 68),Z1812,Z1812⟩,⟨(R u49 Z2712 49),Z6551,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z244,Z3828,Z7247,Z244⟩,⟨(R u88 Z1159 88),(R (R Z5356 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,Z6100,Z2019,Z2019⟩,⟨(R u26 Z2981 26),(R Z6716 u68 68),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4302 u86 86),(R Z7487 u116 116),(R u65 Z452 65)⟩,⟨Z1383,Z5654,Z1383,Z1383⟩,⟨Z2224,Z6215,Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R Z6857 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z680,(R (R Z4789 u36 36) u86 86),Z7723,Z680⟩,⟨Z1536,(R (R Z5811 u48 48) u112 112),Z1536,Z1536⟩,⟨(R (R Z2397 u106 106) u112 112),Z6420,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3316 u112 112),(R Z6979 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7149 u116 116),(R u1 Z37 1)⟩,⟨(R u26 Z882 26),(R Z5050 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1887,(R Z6015 u68 68),Z1887,Z1887⟩,⟨(R u118 Z2791 118),Z6587,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z286,Z3868,Z7286,Z286⟩,⟨Z1235,(R (R Z5383 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6740 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4558 u36 36),Z7622,(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1410 26),(R Z5708 u36 36),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6252,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3215,Z6895,Z3215,Z3215⟩⟩,⟨⟨Z707,(R Z4866 u36 36),Z7762,Z707⟩,⟨Z1606,(R Z5845 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6456,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3696,Z7183,Z88⟩,⟨(R u84 Z998 84),Z5139,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1920,Z6042,Z1920,Z1920⟩,⟨(R u127 Z2840 127),(R Z6620 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3978,Z7357,(R u15 Z318 15)⟩,⟨(R u26 Z1291 26),(R Z5417 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2135,Z6155,Z2135,Z2135⟩,⟨Z3091,(R Z6763 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z567,(R (R (R Z4660 u48 48) u106 106) u112 112),Z7647,Z567⟩,⟨Z1482,(R (R Z5748 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2329,Z6302,Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z6914 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z723,Z4903,(R Z7850 u116 116),Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5882,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6490,Z2541,Z2541⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3735,(R Z7224 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u49 Z2930 49),(R Z6679 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4142,Z7429,(R Z374 u24 24)⟩,⟨(R u26 Z1307 26),(R Z5601 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2152,Z6188,Z2152,Z2152⟩,⟨(R Z3122 u116 116),(R Z6819 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4746 u76 76),(R Z7682 u116 116),(R u15 Z621 15)⟩,⟨(R u26 Z1507 26),(R (R (R Z5775 u36 36) u48 48) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2358,Z6336,Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z6945,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4953 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),(R Z5955 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),Z6516,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,Z7095,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z7123,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R Z5992 u68 68),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6558 u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z262,Z3832,(R Z7254 u116 116),Z262⟩,⟨Z1168,(R (R Z5363 u36 36) u86 86),Z1168,Z1168⟩,⟨(R Z2027 u104 104),Z6106,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3002,(R Z6721 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4354 u48 48) u112 112),Z7577,(R u26 Z469 26)⟩,⟨Z1390,(R (R Z5665 u36 36) u106 106),Z1390,Z1390⟩,⟨Z2235,Z6220,Z2235,Z2235⟩,⟨Z3183,(R Z6873 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z690,(R (R Z4834 u48 48) u112 112),Z7729,Z690⟩,⟨(R Z1549 u90 90),Z5816,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6432,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z6988,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7160 u116 116),(R u1 Z41 1)⟩,⟨Z934,(R Z5077 u86 86),Z934,Z934⟩,⟨Z1896,(R (R Z6020 u68 68) u116 116),Z1896,Z1896⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6592 u116 116),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨Z295,Z3876,Z7295,Z295⟩,⟨Z1247,(R Z5387 u86 86),Z1247,Z1247⟩,⟨Z2096,Z6135,Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4574 u36 36) u48 48) u112 112),(R Z7631 u116 116),(R u15 Z518 15)⟩,⟨(R u84 Z1429 84),(R Z5716 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6260,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3220 118),Z6900,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z711,Z4871,(R Z7788 u116 116),Z711⟩,⟨(R Z1630 u24 24),(R (R Z5853 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),Z6462,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z7030,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z7192,(R u1 Z92 1)⟩,⟨Z1023,Z5147,Z1023,Z1023⟩,⟨(R u40 Z1925 40),Z6052,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2850 127),Z6655,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4014,Z7376,(R u79 Z334 79)⟩,⟨(R u26 Z1295 26),(R Z5465 u36 36),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2140,(R Z6160 u116 116),Z2140,Z2140⟩,⟨Z3096,(R Z6778 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z579,Z4706,Z7655,Z579⟩,⟨Z1494,(R (R (R Z5757 u36 36) u48 48) u112 112),Z1494,Z1494⟩,⟨Z2340,Z6310,Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z6920,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4912 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5895,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6495,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7056,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,Z7229,(R u1 Z201 1)⟩,⟨Z1081,(R (R Z5187 u48 48) u112 112),Z1081,Z1081⟩,⟨(R u118 Z1967 118),Z6080,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2946 113),Z6688,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R Z4262 u86 86),Z7439,Z406⟩,⟨Z1341,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1341,Z1341⟩,⟨Z2156,Z6195,Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4750 u76 76),Z7692,(R u79 Z645 79)⟩,⟨(R u26 Z1511 26),(R (R (R Z5785 u36 36) u48 48) u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2368,Z6347,Z2368,Z2368⟩,⟨(R u63 Z3265 63),Z6965,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4981 u36 36) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R Z5960 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6522 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,Z7102,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7131,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5998 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),Z6567,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z270,Z3854,Z7267,Z270⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2034 40),Z6118,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6730 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z473 26),Z4458,Z7584,(R u26 Z473 26)⟩,⟨(R u26 Z1395 26),(R (R Z5676 u48 48) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2240,Z6230,Z2240,Z2240⟩,⟨(R Z3198 u54 54),(R (R Z6882 u68 68) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z695,(R Z4849 u36 36),Z7743,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5823,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6440 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6995,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7166,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1901,Z6030,Z1901,Z1901⟩,⟨(R u118 (R Z2805 u86 86) 118),Z6607,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩⟩,⟨⟨(R Z299 u86 86),Z3881,Z7332,(R Z299 u86 86)⟩,⟨Z1280,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1280,Z1280⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z6751 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4605 u48 48) u112 112),Z7637,(R u15 Z530 15)⟩,⟨Z1452,Z5724,Z1452,Z1452⟩,⟨Z2300,Z6275,Z2300,Z2300⟩,⟨Z3226,Z6905,Z3226,Z3226⟩⟩,⟨⟨Z715,Z4878,Z7833,Z715⟩,⟨(R u88 Z1646 88),(R (R Z5863 u48 48) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7040,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7199 u116 116),(R u65 Z128 65)⟩,⟨Z1032,(R (R (R Z5153 u36 36) u48 48) u112 112),Z1032,Z1032⟩,⟨Z1931,Z6059,Z1931,Z1931⟩,⟨(R u40 Z2865 40),Z6660,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4035 u48 48) u112 112),Z7391,(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),Z5479,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2144,Z6170,Z2144,Z2144⟩,⟨Z3109,(R Z6792 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z585,(R Z4733 u76 76),Z7663,Z585⟩,⟨Z1499,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1499,Z1499⟩,⟨Z2345,Z6315,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z6933,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u36 36),Z5914,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6500,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3495,Z7062,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3769,Z7234,(R u65 Z225 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5318 u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z1972 u104 104),Z6086,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2955 113),Z6698,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4270 u86 86),Z7448,(R u65 Z434 65)⟩,⟨Z1366,(R Z5625 u106 106),Z1366,Z1366⟩,⟨Z2192,Z6200,Z2192,Z2192⟩,⟨(R u63 Z3140 63),(R Z6834 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4761 u106 106),(R Z7702 u116 116),(R u79 Z656 79)⟩,⟨Z1515,(R (R Z5792 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2373,Z6408,Z2373,Z2373⟩,⟨(R u63 Z3271 63),Z6970,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R Z5968 u68 68),Z1796,Z1796⟩,⟨(R Z2645 u116 116),Z6532,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,Z7108,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,Z7136,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z6008 u68 68),Z1871,Z1871⟩,⟨(R u118 Z2781 118),Z6578,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z275,Z3861,Z7279,Z275⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6124,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u63 Z3024 63),(R Z6736 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4510,Z7596,(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨Z2246,Z6242,Z2246,Z2246⟩,⟨(R u118 Z3208 118),Z6889,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z703,(R Z4859 u36 36),(R Z7756 u116 116),Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5833 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6450,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,Z7010,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7173,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z5129,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1912,Z6035,Z1912,Z1912⟩,⟨(R u63 Z2820 63),Z6615,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7348,(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2130 u106 106),Z6150,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3082,(R Z6756 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4634 u48 48) u112 112),Z7642,(R u79 Z555 79)⟩,⟨Z1478,(R Z5737 u106 106),Z1478,Z1478⟩,⟨Z2313,Z6290,Z2313,Z2313⟩,⟨(R u63 Z3237 63),Z6909,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,(R (R Z4894 u48 48) u112 112),(R Z7841 u116 116),Z719⟩,⟨Z1655,(R (R Z5870 u48 48) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2536 113),Z6478,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7044,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3726,Z7217,(R Z162 u20 20)⟩,⟨Z1046,Z5160,Z1046,Z1046⟩,⟨(R u40 Z1939 40),Z6064,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6671,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z353,(R (R Z4058 u76 76) u86 86),Z7419,Z353⟩,⟨(R u26 Z1303 26),(R (R Z5504 u48 48) u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2148,Z6176,Z2148,Z2148⟩,⟨(R Z3118 u116 116),(R Z6813 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z591,(R Z4739 u76 76),Z7677,Z591⟩,⟨Z1503,(R (R Z5771 u36 36) u106 106),Z1503,Z1503⟩,⟨Z2354,Z6327,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z6940,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4943 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1751,Z5930,Z1751,Z1751⟩,⟨(R u113 Z2577 113),Z6511,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3794,Z7240,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z5343 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1989,(R Z6091 u116 116),Z1989,Z1989⟩,⟨Z2965,(R Z6707 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4294 u86 86),Z7464,(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5639 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R Z6842 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4767,Z7711,(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R Z5800 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2384,Z6414,Z2384,Z2384⟩,⟨(R u127 Z3294 127),Z6974,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R Z5980 u68 68),Z1800,Z1800⟩,⟨(R (R Z2671 u20 20) u36 36),Z6539,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3589,Z7113,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41362 ok41362)
